# Verification boundaries

This chapter states the theorems about the compiler that the book cites: what
each proves, what it assumes and what it does not cover. The oracle modules
hold further theorems that the chapter does not name. Other chapters cite it
for what is Proved. [Guarantees](language/guarantees.md) summarizes it for readers of the
Reference, and the [specifications](specifications.md) record some of its
theorems as claims.

## How to read this chapter

The chapter uses four status words, as
[Claim statuses](specifications.md#claim-statuses) defines them.

- **Proved (oracle)** means a mathlib-free theorem in `lean/VastitasOracle/`.
  `scripts/audit_axioms.lean` audits every such module and admits only
  `propext`, `Classical.choice` and `Quot.sound`.
- **Proved (bridge)** means a mathlib theorem in `lean-bridge/`, the
  [mathematical bridge](appendix/glossary.md#mathematical-bridge), which
  `lean-bridge/Audit.lean` audits.
- **Tested** means a regression or a native test.
- **Planned** means that an issue proposes a statement and nothing
  establishes it.

A kernel theorem stands next to its definition in `lean-kernel/`, and
`scripts/audit_axioms.lean` audits it with the rest of the kernel.

Apart from the mathematical theorems of the bridge, every theorem of this
chapter is about a definition of the kernel. Each
section says, in its first sentence, which of three kinds of definition its
theorems are about.

- A **[public checker route](appendix/glossary.md#public-checker-route)** is
  one of the entry points that `lean-kernel/Main.lean` calls for a request of
  the wire protocol. A theorem about a route has the acceptance of a request
  by that entry point as its hypothesis. It holds for every request that the
  kernel accepts through that route.
- A **component of the current route** is a definition that a route calls,
  such as the finite dispatch engine or the audit of a Core module. The
  kernel's evaluator of Core is not one: no route runs it, and the
  evaluation theorems are stated on it. A theorem
  about a component speaks of the input of that component. It says something
  about an accepted program only through the certificate field or the route
  theorem that connects the request to that input.
- A **[retained composition](appendix/glossary.md#retained-composition)** is
  an older checker entry, such as the old Core checker `checkModule`, or an
  internal adapter that no command reaches: only kernel regressions and oracle modules
  call it. A theorem about a retained composition says nothing about a
  program that the compiler accepts today.

### Find the theorems of a construct

[The public checker route](#the-public-checker-route) is the entry.
It names the entry point of the wire protocol and the oracle modules that
hold the theorems about it. The list below leads from a construct to the
sections that hold its route theorems and its component theorems.

- **Evaluation of pure functions, integers, pairs and control flow.**
  [Indexed term, function and checked-program evaluation](#indexed-term-function-and-checked-program-evaluation)
  holds the component theorems. [Code generation entries](#code-generation-entries)
  holds the theorems on the pure Core of the public route: the route theorem
  `IndexedReverseCore.public_resource_compiled`, and the theorems on the
  certificate of `ResourceSource.check`. For homogeneous integer pairs,
  `VastitasOracle.MidIR.pair_from_core` identifies each operation with Core.
  `pair_projections` proves that the two projections recover the ordered inputs.
  The native probe separately checks reference counts when both fields contain
  the same heap integer. [Pair operations](spec/compiler-ir.md#compiler-ir.registry)
- **Generics, dispatch, abstract types and abstract methods.**
  [Dispatch over indexed bodies](#dispatch-over-indexed-bodies) holds the
  route theorems. The components are the
  [finite dispatch engine](#stage-1a-finite-dispatch-and-checker-composition),
  the [abstract selectors](#finite-abstract-selector-acceptance) and the
  [abstract method contracts](#abstract-method-contract-acceptance).
- **Function values and specialization.**
  [Function values and specialization](#function-values-and-specialization).
- **Packages, modules and names.**
  [Package namespace acceptance](#package-namespace-acceptance).
- **Edit authority.**
  [The public checker route](#the-public-checker-route) holds the
  route theorem on recipients, `public_named_recipients`.
  [Storage and resource programs](#storage-and-resource-programs) holds the
  trace theorem `ResourceSource.original_authority`, which takes the
  certificate of `ResourceSource.check`. No theorem states the footprints
  for this route: `IndexedAuthority.final_footprints`, in
  [Authority over indexed bodies](#authority-over-indexed-bodies), applies
  to the field `pureProgram` of that certificate.
  The components are in
  [Edit authority acceptance](#edit-authority-acceptance) and
  [Authority over indexed bodies](#authority-over-indexed-bodies).
- **Indexed declarations, primitives and the geometry library.**
  [Declarations](#declarations),
  [Primitive registry evidence](#primitive-registry-evidence) and
  [Geometry standard-library migration regressions](#geometry-standard-library-migration-regressions).
- **Presented affine geometry.**
  [Exact affine algebra checker](#exact-affine-algebra-checker).
- **Smooth affine geometry, reverse pullbacks and metrics.**
  [Smooth affine geometry and reverse pullbacks](#smooth-affine-geometry-and-reverse-pullbacks).
- **Frames, change of frame and physical dimensions.**
  [Frames and physical dimensions](#frames-and-physical-dimensions).
- **Free modules, endomorphism fields, spectral pairs and branches.**
  [Spectral observations](#spectral-observations).
- **Transition averages, models and data.**
  [Physical models](#physical-models).
- **Smooth opens, glued objects, covers, and separation, manifold and
  projective claims.** [Gluing two charts](#gluing-two-charts).
- **Storage, resource programs, numerical maps, networks and code
  generation.** [What is outside these claims](#what-is-outside-these-claims),
  the [tensor packing profile](#tensor-packing-profile),
  [Generative owned-map packages](#generative-owned-map-packages) and
  [Explicit diagonal metric certificates and ideal laws](#explicit-diagonal-metric-certificates-and-ideal-laws).

These sections hold theorems about retained compositions only:
[Checked language and independent audits](#checked-language-and-independent-audits)
and
[Stage 0 source correspondence and type safety](#stage-0-source-correspondence-and-type-safety).
Do not cite them for a property of a program that the compiler accepts
today.

## Proof oracle and axiom audit

This section states no theorem about a program. It describes the proof
oracle, its dependency boundary and the audit of its axioms.

The proof oracle in `lean/` imports the implementation's definitions from
`lean-kernel/`. It has no executable target and is not consulted when compiling
or executing `.vast` programs. Both packages pin Lean v4.35.0; the oracle,
executable kernel and generated runtime depend only on that Lean distribution
and the local implementation. Mathlib mathematical alignment is a separate
semantic obligation, not an Oracle build dependency; see
[ADR 0001, section 9](adr/0001-mathematics-first-stdlib.md#9-mathematical-alignment-and-oracle-dependency-independence).

The oracle imports no Mathlib module. It uses core
`Rat.intCast_inj`, `List.mergeSort_perm`, `List.pairwise_mergeSort` and
`List.Perm.eq_of_pairwise`. `Rat` is the type that Mathlib writes `ℚ`;
nonempty coordinate dimension and all theorem hypotheses remain in place.
`ModuleEffects` imports no Batteries module: its
pointwise list relation is the proof-local
`VastitasOracle.Elaboration.Forall₂`, with the nil/cons rules of Batteries'
`List.Forall₂` (including
equal length and positional correspondence). `ModuleElaborated` and
`ModuleCorresponds` use that relation without changing their obligations.
No global `List.Forall₂` declaration is shadowed, so the separate bridge
can import Batteries without a name collision. [History](#history) records
the removal of the earlier imports.

`scripts/check_boundaries.py` reuses the Lean header scanner for every Oracle
source, allowing only distribution, actual kernel/promotion-fixture and Oracle
modules. Both declarative Lake configs and complete manifests are checked:
the kernel has no packages and the Oracle has exactly the local kernel.
Inherited dependencies, renamed/forked packages, redirected local paths, stale
locks and executable Lake overrides are rejected. Local wrapper modules are
scanned as well. This closed graph must be amended when a
package is introduced; it is not a general Lake dependency resolver.
CI checks the boundary before resolution and after the official build, disables
Mathlib cache downloads, and preserves the allowed axiom set.

`scripts/audit_axioms.lean` does not depend on any import closure. It finds each
project package from its `<package>/.lake/build/lib/lean` directory on the Lean
search path and enumerates every `.lean` source module of `lean/` and
`lean-kernel/`, skipping `.lake` and the nested native/numerical Lake packages.
Every source module must belong to an audited group (`VastitasOracle`,
`VastitasKernel`, `VastitasPromotion`, `VastitasPublicTest`,
`VastitasStorageTest`, `VastitasAlgebraTest`, `Main`) and have a built `.olean`.
All library modules, including the `*Regression` modules, are imported together.
Each executable root (`Main`, `VastitasStorageTest.Emit`,
`VastitasStorageTest.NumericalEmit`) defines `main`, so each gets its own
environment. Every oracle module must also be imported by the `VastitasOracle`
root. The audit then selects declarations by their actual defining module,
including private declarations and declarations in other namespaces. It collects
the axioms reachable from them through types, values and constructors in one
exact search; only `propext`, `Classical.choice` and `Quot.sound` are allowed, so
`sorry` (`sorryAx`) fails. It also rejects project declarations whose compiled
code is not their logical definition: `extern`, `implemented_by`, `partial`,
`unsafe` and `opaque`. Structural, well-founded and `partial_fixpoint`
definitions remain permitted, as do proved `csimp` rewrites. The remaining
exceptions are listed in the script with their reasons, and each must still
exist:

- `Main.readBounded`, the bounded stdin reader of the kernel process;
- `VastitasKernel.WireScan.digitRun`, `value`, `array` and `object`, the wire
  pre-scan before `Lean.Json.parse`, which can only reject a request;
- the `partial` functions that Lean generates for `deriving Repr` on nested and
  mutual inductive types. They return `Std.Format` and only render text; and
- in `VastitasOracle.KernelDecode`, the evaluator `evalSpelling` and its
  `unsafe` implementation, and the `partial` functions that Lean generates for
  `deriving ToExpr`. `kernel_decode%` uses them to propose the value of a
  decoder; the kernel checks the theorem that the decoder returns that value by
  evaluating the decoder, so no certificate depends on them.

The nested `Statement` types derive no `partial` `BEq`; `==` uses their total
`DecidableEq`. The audit excludes Lean distribution implementations. It also cannot see elaboration-time evaluation, such as the
`IndexedPromotion` fixture reification (see the module header
and the Validation section below), or
`example` bodies, which create no declaration (`warningAsError` still rejects a
`sorry` there, but not `native_decide`). The derived-`Repr` rule matches by name
and `Std.Format` result type, and the derived-`ToExpr` rule by name, `Lean.Expr`
result type and the `KernelDecode` module. `partial_fixpoint` definitions (none exist today)
would be accepted although their code may diverge where the logical value is the
bottom element. The audit does not replay declarations through the Lean kernel,
and it checks that each `.olean` exists, not that it is current, so the CI run
from a clean checkout is the authoritative one. Both Lake packages set
`leanOptions.warningAsError = true`, and `check_boundaries.py` requires it, so a
warning such as a declaration using `sorry` fails the kernel and oracle builds.
CI runs the oracle `lake env lean` checks with `-DwarningAsError=true`.
`scripts/check_axiom_audit.py` builds isolated fixture packages and checks that the
audit rejects: unused private axioms in each library; unrelated namespaces;
`sorry`; `extern`, `implemented_by`, `partial`, `unsafe` and `opaque`
declarations; a `partial` function that only looks like a derived `Repr`, or like
a derived `ToExpr` outside `KernelDecode`; a
source module without an object file or outside the audited groups; an oracle
module that the root does not import; a missing oracle package; and a stale
exception. These are CI policy checks, not a
native-refinement theorem. `check_oracle_core.lean` exercises nonempty/empty
coordinate spaces, duplicate/Unicode names and positional lists.
The separately built mathematical bridge is described below.

## Token replay and IO

The [token-bearing request](protocol.md#token-bearing-modules) uses the
same wire version as an indexed request. The following claims have
different evidence.

- In `ResourceSource.Wire.TypedProgram`, the `Source.tokens` case records
  the result of replaying the physical sources. The field `admitted`
  identifies the checked package projection and `revision` concerns the
  original input. The field `elaborated` records successful elaboration
  of the token-bearing bodies. It selects an executable `Effects.Module`
  only for a token-bearing entry: the root file has a row, and the entry
  `main` does not stay in the declaration table of its module. Indexed Core
  correspondence for the projection gives no theorem about the additional
  functions.
- `Effects.Native.Output` connects a successful check to the exact
  checked module passed to the compiler. Its `lowered` field states
  that compilation for this header returned the recorded image. Its
  `exactBytes` field states that encoding the emitted text as UTF-8
  returns the image bytes. These are equations about the checker and
  generator. A token-bearing **entry** has no MidIR proof input or
  verification certificate. Neither `--mode` accepts that entry.
- A token-bearing entry can call functions of ordinary modules.
  `LLVM.Callees.Library` records the module of those functions: the link
  of the checked projection with each field of `MidIR.PackageLink.Linked`,
  the translation of its execution phase, the index of each called
  function and the equation `parsed` for the published text. These are
  the checks of a library of the ordinary emitter. No statement relates
  a value of the entry to the two modules: the calls between them, the
  conversions of the arguments and the link are tested.
- An indexed entry can depend on packages containing macros. Its
  [public revision](protocol.md#function-revision-replay) keeps every
  original file and every token row. `DependencyCapture.capture` in
  `lean/VastitasOracle/FlowDependencies.lean` repeats the token and
  body checks before it captures the indexed program. It compares the
  complete revision and LLVM bytes with the public result. The source
  certificate uses all the original texts, including the dependency
  bodies. Its decoder input omits only the redundant token table.
  `DependencyCapture.corresponds` relates that subject to the exact
  header projection used by the emitter, conditional on the successful
  capture and validity of the certificate. The receipt records
  `replayed_dependency_files` and `source_revision_sha256` alongside
  the full `revision_sha256`. This does not certify execution of an
  effectful dependency function.
- The library proofs built by `lake build libraryProofs` cover separate
  mathematical models. In `stdlib/proofs/UTF8.lean`, `WellFormed` is
  the image of scalar encoding. The proofs include its equivalence to
  Lean's UTF-8 validity, injectivity, inverse laws and boundary lemmas.
  In `monad/proofs/StdIO.lean` the identity and associativity laws use
  equality on each initial world. The model also proves that a bind
  passes an error to its continuation and a failed final flush preserves
  an existing nonzero status. `monad/proofs/Input.lean` covers sticky
  read faults, preservation of the destination on failure and the empty
  batch. These modules do not identify the C routines with the models.
- **Tested.** `tests/stdio.lean` checks source acceptance, dependency
  modes, stale revisions, changed token tables, name capture, loans and
  consumption on both arms of a branch. The native tests observe bytes
  on both output streams, the next input token, failure recovery and
  process status. The [input benchmark](development/validation.md#integer-input)
  measures execution and checks each value. These results assume the
  host ABI, LLVM, Lean runtime, allocation and system IO. They do not
  prove a native refinement, a resource bound or an IO law.
- **Checked and tested for files.** The same kernel checks `io.fs`,
  `io.file(f)`, transfers of ownership, byte loans and the mutation of
  destinations, including in unused functions. The
  [file tests](development/validation.md#file-io) exercise those checks,
  compare native observations with Rust on the same host and replace
  host calls to count closes and inject errors. The tests assume the
  [runtime layout](internals/driver.md#the-generated-runtime), the host
  ABI and the operating system's file semantics. The stream models above
  have no file descriptors, seek positions or buffered writers. No theorem
  identifies a file operation with its Rust or POSIX implementation.

## Closed finite LLVM executables

For each finite-indexed function in an accepted protocol 10 input,
`VastitasOracle.ResourceSource.physical_finite_function` gives its replay in the
declaring package and lexical module. The kernel matches the schema and
object binders, parameters, result and body against the source file even
when no call selects the function. The package loader supplies the file bytes
and their global offsets. [Protocol 10](protocol.md)

For an ordinary function over a canonical smooth object, the kernel
checks the symbolic body and then checks each discovered specialization.
`IndexedFunctions.prepared_env` identifies the prepared declarations
with the resolved declarations extended by the recorded `sharp` bindings.
`prepared_indexed` preserves the entire indexed environment. The Core
audit checks the bindings with the existing metric rules. The
[Stage 3 tests](stage3-acceptance.md#c13) compare the values of the
library gradient before and after reverse compilation. These tests give
no native refinement theorem.

For an ordinary singleton, `VastitasOracle.ResourceSource.physical_singleton_function`
identifies its declaration in the same input. For a flat `main`, its physical
file index equals the entry index. The checker replays the body even
when no call uses it. In indexed stream callbacks the checker replays
the `show_or_exit` initializers and `write_line_or_exit` statements.
It checks the receiver and the normalized source spelling of each label.
A direct `Int` entry cannot carry an output observation.

A function with a `for`, `while` or `loop` statement has a cycle in its
control-flow graph, unless no path of the loop repeats. The checks of both
MidIR phases accept a backward edge only when it is the one edge back to a
header that dominates its source, the blocks of the loop follow the header
without a gap and no other edge enters them. The check of the LLVM model
requires only that each header has one backward edge. The other rules hold for
the module because it is the translation of the checked MidIR. The kernel
reports whether the module of an executable has a backward edge, and the
evidence depends on the run of its entry:

- A run within the [limits of the execution](language/limits.md#limits-of-llvm-builds)
  has the same evidence as a program without a loop. The kernel evaluates the
  entry in Core, both MidIR phases and the LLVM model and compares the
  integers.
- For a longer run, the kernel compares no value.
  For a loop with indexed primitives it first checks that the bounded
  prefix has completed each block with a primitive call and taken a
  backward edge. Exceeding the budget of one call still stops the build.
  This check gives no bound on the operands or work of later calls.
  `VastitasOracle.ExactFlow.published` states the structural evidence. Its
  premise is an artifact whose MidIR phases both pass their checks. It
  concludes that the module is the translation of the lowered checked Core and
  that the complete bytes parse to the module.
  `VastitasOracle.ExactFlow.core_entry_total` adds that the Core entry returns
  an integer. No theorem states that the module computes the
  same integer. Native tests compare such programs with known values.

For exact control flow, the LLVM reader checks the output calls and label
bytes as part of the module. The execution model checks the integer result.
Native tests cover decimal formatting, stream selection and write order.
The proofs do not establish the behavior of the C formatter or OS writes.

Such a module can also hold finite values. The model has the finite tables of
the checked lookups, and the reader accepts a table only when its text is the
print of its rows. For an ordinal outside a table, the model and the function
of the table both return `0xffffffff`.

`VastitasOracle.FlowRefinement.translate_computes` compares each function of
such a module with its execution MidIR function, for every call depth and all
arguments of the parameter types. Each value of the execution function is the
value of the function of the model. The model holds a finite value as its
ordinal and an object, an indexed value or a package as its runtime value.
Without calls of indexed primitives, the converse holds too: each value of the
model is a value of the execution function. A runtime call reads erased values,
so with such calls the theorem states only the first direction. The limits of
the evaluator turn a value into an error and never into another value. The
theorem does not relate the functions to Core.

`VastitasOracle.Composition.straight_computes` relates the straight functions
of a program to Core. The Core body of a straight function has only literals,
bindings, operators, conversions, pairs and calls over `Nat`, `Int`, pairs of
them and `Bool`, without a branch, and each function that it calls is straight.
Before the kernel publishes a program, it checks each such function against
its Core body. For every list of arguments the Core call has a value, and the
function of the model returns that value at every large call depth. For another
function, Core and both MidIR phases are compared only at the entry.

When every integer of the entry function is a literal that `main` returns, the
module holds each one as its exit status in an `i32` and calls no runtime
function for it. The instruction prints the literal in a comment, and the
reader accepts it only when the status is the one of that literal.

A call of an indexed primitive in such a module names an entry of the
module's table of runtime calls. `VastitasOracle.ExactFlow.translated_primitive`
shows that the entry is the runtime call of the binding that the checked
program declares. `VastitasOracle.ExactFlow.primitive_call` shows that the
modeled call returns the erased value of the Core call. It uses
[runtime erasure](#primitive-and-package-semantics) of the primitive registry.
Before the kernel accepts a build, it evaluates the entry in Core, both MidIR
phases and the LLVM model and compares the integers. The compiled Lean
definitions, the adapter generated by `cli/Runtime/Primitive.lean` and the linked Lean
runtime are premises, and native tests cover them. The
[assumption registry](spec/assumptions.md) has an entry for the compilation of
the definitions and none for the adapter, because no registered claim uses it.
Three calls of the same table build a package, read its witness and read a
field. A pullback of the reverse mode is a call of the function that the kernel
generated for its site. The proof modes refuse programs and libraries with calls of
indexed primitives before locating the proof oracle. No certificate covers
those runtime calls.

`VastitasOracle.ResourceSource.physical_import` binds each import in the
accepted input to its lexical owner, visibility, path, alias and terminating
semicolon. `VastitasOracle.ResourceSource.physical_module` binds each named
child module to its declaration in the parent file. The loader supplies the
manifest dependency mapping and the file contents.

`VastitasOracle.ExactFlow.published` and `VastitasOracle.ExactFlow.correspondence`
apply to the public checker route when it returns the artifact of a program or a
library and the complete input bytes parse to its modeled module. The first
identifies those bytes with the canonical printer, the target header with the
requested header, and the execution revision with that of the checked protocol 10
request. The second is about a program that runs within the limits of one
compilation.

The original Core entry evaluates to the same mathematical integer at every
fuel at or above its certified bound. Both MidIR phases evaluate to that
integer at the bound. The modeled public LLVM entry executes its calls, table
reads and phi nodes and returns the integer's residue modulo 256. The
package linkage records each original symbol and its disposition. Removing
unused dependency functions preserves evaluation of the retained Core
bodies at every fuel. Linking, machine execution and checking individual
compilations in Fast or Official mode have separate evidence.

## Resource entries in LLVM

A checked `resource fn main` is one more function of the
module of the pure functions that it calls. The rules of that module hold for
it. `VastitasOracle.ResourceProgram` states what its storage calls add.

`correspondence` binds the operands and the order of the physical calls, in both
arms of each branch, the target header and every byte of the parsed module.
`source_run` and `entry_process` are about a run that ends within the limits of
one compilation. The Core evaluator gives each scalar body its value, each
branch takes the arm of its `Bool`, and the process performs the calls that the
storage checker resolves for the plan with these arms. The success status is the
returned Core integer modulo 256, at every sufficient fuel. The operators of the
scalar bodies use the method selections in the revision's `resource_values`
pass.

The modeled runtime supplies the outcome of each call. After arena acquisition,
a failed call ends the trace and the entry releases the arena on both success
and failure. A program without a storage call on any path creates no arena. For
a NativeFast GEMM, the first call operand identifies the common live
representation of both inputs and the output. Literal coefficients retain their
component bits. A view coefficient names its allocation and offset. Native LLVM
regressions exercise real and complex identity copies and matrix products at
both widths. Refinement of the [generated runtime](internals/driver.md#the-generated-runtime),
including its GEMM adapter, to this model remains open.

An extent can be a `Nat` or `Int` value of the entry. The symbolic storage
checker leaves a guard for each fact that depends on it, and the entry computes
that guard with unbounded integers before the operation that needs it.
`VastitasOracle.StorageShaped.range_tests` and `guard_tests` show that a test
gives the value of the narrowing or of the guard at every valuation of the
extents. `effect_action` shows that the operation at the extents of a run is the
action of the checker. `source_run` then gives the calls of the plan with the
extents and arms of the run. `VastitasOracle.Constitution.storage_safe` adds
that this plan is memory safe, and that a run that stops at a false guard
performs a prefix of the calls of the source, releases the arena and returns 1.
The conversion of an extent to a 64-bit word and the message of a false guard
belong to the [generated runtime](internals/driver.md#the-generated-runtime).
The runtime has separate proofs of byte access and initialization in a
model of regions. The driver checks the complete runtime module against its
generated bytes. Native execution of that module remains a testing boundary.

### Scalar transfers

A resource entry can write a computed scalar to a cell and use the value
of a later read. The kernel checks the ordered operations of both arms
before selecting the executed path. `MidIR.StorageEntry.CellReplay`
reconstructs each scalar from the pure expression or the most recent
write to the addressed cell, tracing copies and packing back to their
sources. It does not allocate the represented buffer. In the LLVM model
the transferred components are checked at the write and supplied at the
read, indexed by their unique slots.

For a layout that passes `checkLayout`,
`VastitasOracle.StorageEntry.coordinate_iff` proves that a byte address
decodes to a given logical cell exactly when the indices are in bounds
and that cell starts at the address. This excludes padding and the bytes
inside an element. The equations `cell_fill`, `cell_store` and `cell_copy`
give the value of a read in the replay log. In particular, a copy follows
the source at the same logical indices before the copy, even when the
views have different leading dimensions or transposes.

`VastitasOracle.ResourceProgram.cell_run` relates the source, the two
MidIR stages and the calls for a checked run. `cell_process` gives the
outcome of the ordered calls through the first host failure, including
cleanup. The proof subject records the slots and raw component words of
a closed run. A certificate for the integer result requires the exact
transcript of the source run and agreement with the parsed LLVM model.

An output of GEMM or of a diagonal operation that feeds a read introduces
a host input. A reference run supplies zero of the required representation
at those inputs. Its result is conditional on that choice. The compiler
reports `external_cells` and refuses a closed result certificate in
either proof mode. Generated code reads the actual numerical result.
The proofs do not establish a floating-point theorem about those foreign
operations or a refinement theorem for the machine code.

## Independent mathematical bridge

The theorems of the bridge are Proved (bridge). No public checker route calls
the bridge; each section that states bridge theorems says which kernel or
oracle definitions they read.

`lean-bridge/` supplies the
[Daleckii–Krein theorem](daleckii-krein.md) in
`VastitasBridge.Analysis.DaleckiiKrein`. It proves the real Fréchet derivative of
Mathlib's actual `cfc` on self-adjoint elements at a finite-spectrum basepoint,
and specializes to finite complex Hermitian matrices without a simple-spectrum
assumption. The theorem documentation records all regularity assumptions and
the separate obligations for future AD/Core/native realization. The same
namespace holds its typed Hermitian lift and its cotangent action, and
`VastitasBridge.Spectral` the Mathlib meaning of the spectral checks, as
[Spectral observations](#spectral-observations) states.

This independent Lake package uses Lean v4.35.0 and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, with every transitive package locked.
The existing kernel/Oracle closed dependency graphs remain unchanged; neither
may import `VastitasBridge` or Mathlib. The bridge depends one way on the actual
`../lean-kernel` and `../lean` packages by path, so it can prove the kernel
correspondence below. The boundary checker additionally checks several things:

- the bridge's toolchain;
- its direct dependencies: the pinned Mathlib commit and exactly those two path packages;
- its pinned Git manifest;
- its imports: Mathlib, the bridge itself, the kernel and the Oracle;
- its targets: one library, `VastitasBridge`, with its default root, and no
  executable;
- its sources: every file under `lean-bridge/VastitasBridge/` is in the import
  closure of the root module, so `Audit.lean` audits it.

Its negative regressions cover bridge leakage into kernel/Oracle, unpinned or
redirected dependencies, extra or redirected path packages, Lake overrides, an
executable or a second library, and a source outside the closure of the root.

`.github/workflows/lean-bridge.yml` builds and checks this package independently,
using only the Mathlib cache needed by its imports. `lean-bridge/Audit.lean`
requires the principal theorem names to exist, among them every bridge
theorem that an acceptance record names, and audits the transitive axiom
dependencies of every declaration defined in a `VastitasBridge` module,
selected by defining module so private names are included; only `propext`,
`Classical.choice` and `Quot.sound` are allowed. Official `leanchecker` replays
the bridge modules against their imported environment. This is not a separate
verifier or a fresh replay of all imported Mathlib declarations. The
Daleckii–Krein proofs claim no public `std` API, executable AD implementation
or source/native refinement. The executable reverse pass of the smooth profile
has its own section,
[smooth affine geometry and reverse pullbacks](#smooth-affine-geometry-and-reverse-pullbacks).

## The public checker route

**The route and its components.** This section is the entry to the
chapter: it names the entry points, and the sections on each construct state
the theorems about them. Of the theorems that this section names,
`public_named_recipients` is about the route: it takes the `CheckedInput` of
`ResourceSource.Wire.check`. The other theorems of `EditRecipients` are about
components: the recipient resolver `recipientPackage` and the lowering and
reconstruction functions of the authority assembly. The kernel lemmas
`ContextIndex.get?_eq` and `letTyped_iff` are about a component, the type
audit of Core.

Plain `vastitas check` uses the kernel action `check`. The `check-entry`
action also requires an entry, without generating code. Since v0.1.1,
`vastitas build` requests `llvm-build` with the host triple and layout.
A failed translation produces a diagnostic and no executable.
`lean-kernel/Main.lean` reads the version of the request
first and rejects every version other than the schema epoch 10
([Other versions](protocol.md#other-versions)). All actions share the
following checker.

| Wire input | Independent acceptance | Native generation |
| --- | --- | --- |
| Protocol 10 | `ResourceSource.Wire.typeCheck` | `LLVM.Emission.emit` or [the token entry generator](#token-replay-and-io) |

`TypedProgram.admitted` states that `ResourceSource.Wire.check` on the
selected projection returns the recorded `CheckedInput`. With the entry
rule for an indexed preview or build, `LLVM.Emission.emit_eq_check` proves
that emitting from that input gives the result of `LLVM.Emission.check`
on the same projection and target. This includes failure diagnostics.
The driver does not have to run the package checker again to obtain that
result.

A request with the field `legacy_geometry`, which the driver writes for
every flat program and for the packages without the records of the indexed
envelope, takes the same route. Its checked program
(`ResourceSource.Program.pureProgram`) ends with the compatibility profile
that the field asks for, so the theorems about
`ResourceSource.Wire.CheckedInput` hold for it, with the profile as one more
package of the checked program. The profile is no package of the request
JSON that the namespace receipt prices. No theorem is about the retired
versions 2 to 9 ([History](protocol.md#history)): the kernel rejects their
requests by their version alone, so no `CheckedInput` exists for one.

`LLVM.Emission.check` lowers the program of exactly the certificate that
`ResourceSource.check` returns. For a program without a resource entry that is
the pure Core with its reverse passes compiled. For a resource entry it is the
value library with the checked entry schedule, whose native plan
`Storage.Native.compile` audits.
[Code generation entries](#code-generation-entries) states the theorems.

In the oracle module `ResourceSource`, `namespace_work_bound` and the
theorems named `public_…` take the `CheckedInput` that the entry point
returns for a request. Its other theorems,
such as `original_authority`, `pure_entry_main_total` and
`actual_entry_closed`, take the certificate `Checked` of
`ResourceSource.check`, which that `CheckedInput` holds as its field
`checked`. `IndexedAuthority` states the theorems
about `Indexed.AuthoritySource.checkProgram`, the checker of pure bodies that
the entry point calls on the pure program.

The wire names the recipient of grants, delegations and transfers by its
manifest package name ([Named recipients](protocol.md#named-recipients)).
`VastitasOracle.EditRecipients.named_recipient_iff` characterizes
actual acceptance by exactly one root-reachable manifest-name candidate.
`named_recipient_preserves_identity` retains the original package record.
`legacy_recipient_iff` is about a component: the resolver's case of a
recipient given by a source location, which resolves exactly by location
lookup. No decoded request holds such a recipient.
`lower_grant_resolves` and `lower_transfer_resolves` connect the real lowering
functions to that resolver, their exact returned scope and their issuing module.
`reconstruct_declared` is proved by induction over the actual `for` loops of
`Authority.reconstruct`: every delegation and transfer it returns is the lowering
of a raw entry that a module of the input declares. `reconstruct_grants_declared`
proves the same for the `mapM` in `Edit.reconstructGrants`. The composed theorem
`public_named_recipients` holds for every `ResourceSource.Wire.CheckedInput`.
Each grant, delegation and transfer of the accepted certificate is issued by the
declaring module. Its recipient is the declared module path in the resolved
package; a manifest name resolves only to the unique root-reachable package with
that name. The certificate's
`DeclarationsCorrespond` still replays `reconstruct` exactly as `prepare` runs it,
so that conjunct is an executable consistency check, not independent evidence.
These are decoded-input guarantees, not authentication of files/authors or a
proof of parsing/native refinement.

The current pure Core typing and terminating-evaluation chain is
`IndexedCore` → `IndexedEvaluationSafety` → `IndexedFunctionSafety` →
`IndexedArgumentSafety` → `IndexedProgramSafety`, with the public receipt
connections in the oracle modules `ResourceSource` and
`IndexedReverseCore.public_resource_compiled`.
The actual promotion/add/maximum fixture is covered by `IndexedPromotion`.
The indexed Core type audit builds a first-match symbol table from each
function's ordered lexical context. A `let` extends only its body and an
`unpack` introduces the witness and fields in their original order.
`ContextIndex.get?_eq` proves each indexed lookup equals the specified list
lookup even for repeated symbols. `ContextIndex.exactRefs` preserves the
ordered object references used by scope, freshness and primitive checks.
`letTyped_iff` derives the validity of a `let` result from its checked body.
The type audit still checks the value, rejects a symbol already in scope and
checks the body in the extended context. This avoids walking a nested chain
to inspect the same terminal result at every enclosing `let`.
Resource receipts, native generation and floating-point results keep the
separate boundaries described below. These results do not supply full source
specialization correspondence or native refinement.

The repository also retains the earlier Stage 0 Core checker and its proofs.
`checkModule` and `LegacyIndexed.check` are **not Main's public entry points**. Their theorem statements remain valid for those
APIs; their source correspondence and old `Semantics.Eval` results cannot be
transferred to the current indexed pipeline without a separate proof. Shared
namespace, dispatch and authority helpers can still be live. The kernel
executable does not contain these entry points: the import closure of `Main`
holds none of their modules. The sections below identify the retained
compositions explicitly; the indexed sections describe the current Core and
public acceptance connections.

Two internal adapters of the indexed pipeline are retained compositions as
well: `FunctionSource.Compiler.checkProgram` and `DispatchSource.checkProgram`. No entry point of `Main` calls them. The
entry points call `Indexed.AuthoritySource.checkProgram`, which runs the
shared passes `Compiler.checkPass` itself.
[Indexed declarations, bodies and public acceptance](#indexed-declarations-bodies-and-public-acceptance)
says which of its theorems are about an adapter and which are about a
shared pass.

## Checked language and independent audits

**Retained composition.** The theorems of this section are about the old
Core checker `checkModule`, which no command reaches. This section describes
the earlier `Term`,
`CertifiedModule` and their audits. Current public compilation uses
`Indexed.Core.Term` and `Indexed.Core.Typing.CheckedModule` instead.

The checked `Term` language retains normalized integer literals, finite
operator and builtin constructors, resolved variable and function symbols,
types, object references, and dependent call substitutions. Object identity
metadata remains available through checking and is erased during code
generation. The formal evaluation relation operates on this actual `Term`
language and uses the actual runtime objects, points, morphisms, and packages.
It also includes the closed `Pair<Nat>` / `Pair<Int>` types, construction and
projections. The declaration/expression correspondence and whole-core safety
proofs cover these operations. Separate [stdlib numerical contracts](stage1a.md#promotion)
cover the value policy of promotion and its arithmetic callers.

Successful core `checkModule` runs two independent audits after elaboration:

- `Typing.auditModule` checks the structural typing rules for every term,
  including variable lookup, operand types, dependent arguments and their
  final substitutions, branch identities, packages, parameter and return
  scopes, and uniqueness of function IDs and fresh nominal references.
- `Dependency.auditModule` checks that every call refers to an earlier
  function in the finalized order. This establishes acyclicity independently
  of the topological sorter's implementation.

The typing rules are defined separately from the elaborator's control flow;
they are not defined as the statement that elaboration succeeded.
`VastitasOracle.checkModule_typed_and_ordered` unfolds the actual core checker
and proves that acceptance yields its actual elaborated module satisfying
both `Typing.ModuleWellTyped` and `Dependency.ModuleOrdered`.

`CertifiedModule` still carries the smaller annotation postcondition:
compatible endpoint bases and agreement between each body's annotated result
and its declared return type. `certifiedModule_annotation_property` is the
projection of that subtype property. It does not establish the stronger
typing, dependency, or source-correspondence results. The adapter
`LegacyIndexed.check` repeats the independent audits, so constructing this
weaker certificate directly cannot bypass them.

## Stage 0 source correspondence and type safety

**Retained composition.** The theorems of this section are about the old
Core checker `checkModule`, which no command reaches. These
source-correspondence theorems
apply to the old decoded `RawModule`/`CheckedModule` pipeline. They do not prove
source correspondence for the current indexed checker.

`VastitasOracle.Elaboration.checkModule_source_correspondence` proves the
independent `ModuleCorresponds` relation between an accepted decoded core
`RawModule` and the actual checked module. Parameter and return annotations
retain their source type and index resolution. Expression and block
correspondence covers name resolution, normalized literals, finite operators,
calls, local annotations, lexical scope, and `let`/`pack`/`unpack` lowering.
Every core source declaration has a corresponding checked function, every
checked function has a core source declaration, and reordering cannot drop or
synthesize functions. The selected entrypoint corresponds to the finalized
function named `main`.

`VastitasOracle.Safety.evaluation_total_and_typed` proves finite big-step
evaluation and type preservation for every checked term constructor, assuming
typed contracts for its callees. The verified dependency order discharges
those contracts for the entire module.
`VastitasOracle.ActivationSafety.checkModule_total_for_arguments` states that
if the actual core `checkModule` accepts, every function in its result
evaluates to a value of its declared return type for every well-typed argument
environment. The caller does not need to supply an additional freshness or
injectivity hypothesis.

Nominal references are interpreted in a world local to each function
activation. These interpretations are **not injective**:
different static identities may denote equal runtime descriptors. For example,
an object-returning helper can give its result a fresh static identity while
returning the same descriptor it received. Fresh activation and local
allocation preserve existing meanings without equating distinct identities.

For `Point<X, S>`, value typing states that the runtime point's target and
source equal the interpretations of `X` and `S`. Morphisms preserve the same
endpoint correspondence. Packages hide their object's identity while retaining
the association with their point; opening a package introduces a fresh local
reference. The proofs also connect the actual `checkApply`, `checkCompose`,
`checkPack`, scope-checking rules, and dependent substitutions to these runtime
properties. Scope permits canonical bases and references already represented
by enclosing object bindings or the types of enclosing values.

## Stage 1a finite dispatch and checker composition

**Component of the current route, and a retained composition.** The
theorems on `Dispatch.checkWith` and on `DispatchChecker.Family` are about
the finite dispatch engine, a component that every current route uses
through `Authority.assemble`. The corollaries on the builtin wrapper
`Dispatch.check` and `VastitasOracle.DispatchLowering.checked_call_pair_result`,
a theorem about the old Core audit, are about retained compositions that no
command reaches.
Current all-body/target/Core correspondence is in the indexed dispatch and
authority acceptance theorems:
[Dispatch over indexed bodies](#dispatch-over-indexed-bodies) and
[Authority over indexed bodies](#authority-over-indexed-bodies).

The live reusable finite engine is `VastitasKernel.Dispatch.checkWith`, called
with the independently reconstructed nominal hierarchy. The old `Dispatch.check`
is a retained wrapper fixing that hierarchy to the builtins. The
theorems below are in `VastitasOracle.Dispatch`. Public ground types are Nat,
Int, Bool, and Unit. Specificity uses the product of nominal subtyping and
implication of normalized requirements, including `HasOrder ⇒ HasEq`. It does
not compare the sets of keys on which methods happen to apply. Static tuple
facts are the intersection of argument facts; the empty tuple has no facts.

`Optimal` and `Selection` are independent of the candidate-selection algorithm,
but are stated over the kernel's executable `applicable`, `moreSpecific`,
normalization, tuple-fact and hierarchy definitions. Those definitions specify
the order used by the theorems. Their correspondence with the prose product
order is supported by code inspection and regressions, not a separate theorem
deriving these helpers from an independent mathematical specification.

- `checkWith_sound` connects successful execution to the independent `Optimal`
  and `Selection` conditions. It also establishes actual normalization,
  unique method identities and normalized signatures, realizable method
  conditions, and the correctness of every selected row. Ambiguity checking
  covers the entire enumerated universe, including keys outside the declared
  callable domain.
- The builtin-wrapper corollary `check_key_universe` proves that the enumeration contains every concrete
  tuple of the declared arity, has exactly `4^arity` elements, and has at most
  4096 elements. `domain_coverage` proves that every declared callable key has
  a selected method.
- `winner_selection` applies to the current parameterized engine; `winner_sound`
  is the builtin-wrapper corollary that the selected ID belongs to the unique optimal
  method. The wrapper's `winner_identity_unique` additionally proves that no other record
  in the accepted family has that ID, including inapplicable records.
- `applicablePairs_complete` characterizes the exact list of applicable
  method/key pairs exposed for ground body checking. It includes losing
  methods and keys outside the callable domain.
- `checkWith_permutation_success` proves that permuting method records preserves
  acceptance and the exact winner rows. `checkWith_order_independent` states the
  corresponding equality of selections. Stable IDs remain attached to their
  records; these theorems do not equate unrelated IDs reassigned by a frontend.

The generic `checkWith` engine and its soundness/permutation theorems use the
same algorithm for other validated finite hierarchies. Synthetic multiple
inheritance and triple-intersection tests exercise that engine. They do not
extend the public four concrete key types or authorize further capabilities.

`VastitasOracle.DispatchLowering.selected_target_sound` connects the backend's
actual family-check and target-selection evidence to domain membership and
the unique optimal method. In the same namespace, `checked_call_pair_result`
proves that the independently audited old-Core call result equals the Pair
element type of its actual looked-up signature. It does not add a source
rewriting equivalence claim.

The finite Stage 1a implementation passed repository validation and hosted CI,
including the proof/axiom audit and macOS/Linux compiler builds without mathlib
([acceptance run](https://github.com/MGYamada/Vastitas/actions/runs/40336834442)).
This is not completion of all Stage 1 features in the historical design.

The proofs contain no `sorry`, `admit`, or project-specific unproved axioms.
CI audits declarations from the actual project modules against Lean's standard logical axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

## Public verification modes

This section states no theorem. It describes the route of `--mode=fast` and
`--mode=official` in `check` and `build --llvm-preview`, which
[Verification modes](guide/cli.md#verification-modes) in Appendix A
specifies.

Both modes build, inside the driver, the stage certificate of the LLVM
module's publication kind: `VastitasOracle.FlowCertificate` for a program, and
the matching certificate for each other kind that
[Verification modes](guide/cli.md#verification-modes) lists.
The certificate binds the physical files, the function revision, every LLVM
byte and, for a program with `main`, the integer result. It does not state
the checker's acceptance, the selected Core or either MidIR stage. The driver adds the proof that the public wire program decoder
accepts the physical files and manifests, with every manifest cursor step
checked in Lean. For each source file that contains `resource` or `indexed`,
the kernel runs the decoder's scan for exact declarations and realizations on
the file's text. It exports the result with the standard Lean environment and
seals the export. Fast replays the sealed export with the pinned `nanoda_bin` and
reports `official_kernel_checked: false`. Official replays it with
`leanchecker --from-export` and reports `official_kernel_checked: true`.
A rejected replay is an error in either mode, and neither mode falls back to
the other.

The driver splits the proof by function so that each Lean process
elaborates a bounded piece of a program. The kernel
decodes the function rows of a package in chunks of at most 48 KiB of row
text, then decodes each module around the decoded functions. It compares the
printed LLVM lines of consecutive functions in chunks of at most 16 KiB.
Lemmas of `VastitasOracle.CertificatePackages` and
`VastitasOracle.FlowCertificate` join the chunks. For a module split across
chunks without output statements, the proof checks the absence of observations
in each chunk. One lemma proves that encoding a list of JSON rows preserves
every row in order. Replay can then check the module's array directly.
The JSON decoder walks the keys of each object in order without copying
them to an array. The printer of a program gives each line as a list of
pieces. For the lines of a group of functions or finite tables, `flow_lines%`
splits a captured line at the ends of these pieces. It uses the split only if
the pieces join to the original line. Otherwise it keeps the whole literal.
The kernel checks equality with every piece, and it checks the operands and
the edges of the functions of the same group. The regression changes an operand
and, separately, one byte in a constant's terminator. Both changes must
fail that equation.
The certificate's wire names the package rows of the decoder instead of
spelling them again. A single function is one piece, so the size of one
function still has a bound.
The checker of each mode replays the whole sealed export in one process, so
its time grows with the program. On macOS the Fast replay sets
`MallocLargeCache=0` for that process. This asks the
[system allocator](https://github.com/apple-oss-distributions/libmalloc/blob/main/src/malloc.c)
to release large allocations between declarations. It leaves the checker,
the export, the axiom policy and the required declaration count unchanged.
The setting imposes no hard memory limit.
[Verification modes](guide/cli.md#verification-modes) gives the measured sizes.

The driver's verifier is a port of the qualification verifier under
`experiments/compiler_validation/boxed_certificate`. `cli/Tests/Generator.lean`
compares every generated Lean module of 23 recorded programs with the text of
the reference. CI requires the receipts of both modes to seal the same
certificate for the same revision as the reference. The built proof oracle and
the kernel library beside it are premises of both modes, as they are of the
qualification. The driver compares the sources of that library with those of
its own kernel. The capture worker reports a digest of the sources of both
packages. Lake embeds it when it compiles the oracle, and it compiles that
module again after each change of a source. The driver accepts only the digest
of its own sources, so it refuses an oracle of another version and one that is
older than its sources. The driver trusts the compiled modules themselves: it
does not notice a module that was compiled or replaced without Lake.

`build --llvm-preview --mode` runs the same route for the target of the host
before it links. Its second kernel call writes the proof input of the same
request, and the driver requires that call to return the module of the
build's own call. A rejected replay installs nothing. In v0.1.0 both modes
are opt-in, and a command without `--mode` makes no verification claim.

## Independent internal Lean export audit

This section states no theorem. It describes the command
`vastitas audit-lean`, which no public checker route calls.

`vastitas audit-lean EXPORT.ndjson` is an opt-in cross-check of an already
generated `lean4export` NDJSON proof environment. It runs the third-party
external checker `nanoda_bin` that the official Lean release toolchain
distributes. Vastitas neither bundles nor builds a checker. That Lean distributes
nanoda does **not** make nanoda the official Lean kernel. A completed receipt
names the checker, its toolchain and the declaration count, and states that the
result is internal-only, conditional on the supplied environment, and not
authenticated against the standard Lean axioms. It **must not** be interpreted
as `kernel_verified` or `official_kernel_checked`, as successful public
source/IR acceptance, a completed constitutional theorem, or checked native
refinement.

**Distribution and identity.** The checker is the `bin/nanoda_bin` of the
pinned `leanprover/lean4:v4.35.0` toolchain in the elan directory under
`ELAN_HOME` (default `~/.elan`), as Lake locates its bundled checkers. It is
never taken from `PATH`. Before checking an export, Vastitas requires:

- the toolchain directory exists, and its `lean` and `nanoda_bin` are regular
  executable files in its own `bin` directory;
- `lean --version` reports exactly version 4.35.0, release commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and this host's platform
  (macOS or Linux, arm64/aarch64 or x86_64);
- `nanoda_bin --help` reports `nanoda_bin 0.4.19`, the version Lean 4.35.0
  builds from nanoda commit `3a24072` with upstream's release profile
  (overflow checks on).

Any other outcome is an `E_LEAN_AUDIT_CHECKER` error. There is no Cargo,
source-download or alternate-checker fallback. These checks detect missing,
stale, foreign-platform and mismatched installations. They rely on the
binaries' own version reports and do not authenticate the files against local
tampering: the installed toolchain is trusted exactly as the official-kernel
path trusts it. `cli/Audit.lean` checks the pinned identity against the CLI and
kernel toolchain files at build time. The dependency boundary tests
check that the proof project uses the same pin.

**Policy and protocol.** `config/nanoda-internal-audit.json` is an upstream
nanoda configuration without its export path. Vastitas adds the absolute
`export_file_path`, writes the file to a private temporary directory and runs
`nanoda_bin CONFIG` there. Upstream ignores unknown configuration keys, so the
Lean build rejects changes to the reviewed policy, including any extra key. The policy allows
exactly three axiom **names**: `propext`, `Classical.choice`, and `Quot.sound`.
`unpermitted_axiom_hard_error` is true, and `unsafe_permit_all_axioms` is false.
This rejects even *unused* exported declarations of other axioms.
`sorryAx` and `Lean.trustCompiler` are not whitelisted; any relaxation requires
explicit constitutional review. In Lean 4.35.0, `Lean.trustCompiler` was
removed. An ordinary Lean/Mathlib environment containing other declarations of
axioms may fail this strict export policy even when the intended theorem does
not use those axioms. Prepare an appropriately scoped export instead of
silently weakening the policy.

The name policy does not authenticate statements or the referenced
environment. For example, a supplied `propext : ∀ P : Prop, P` is well-typed
as an assumption and passes the policy, and a theorem that every proposition
holds then checks against it. It proves nothing under the standard Lean
assumptions. nanoda also compares rendered names, so a single-component name
spelled `Classical.choice` passes as well. The CLI therefore reports a
**conditional** check relative to the supplied environment, even for exports
with no axioms. It never reports that the standard axiom environment was
verified. Regressions exercise both spoofs, unsafe and duplicate declarations
of allowed names, and unpermitted names.

**Supervision.** nanoda runs in its own process group under the compiler's
supervised capture. Rejection, panic, crash or an unexpected report becomes an
`E_LEAN_AUDIT` error with the checker's exit status and a bounded diagnostic
excerpt whose control and bidirectional formatting characters are escaped.
Success requires nanoda's exact success message with at least one declaration
and no diagnostics. An interrupt stops and reaps the checker. Like the compiler
backend, a live checker has no wall-clock limit. The included minimal theorem
fixture is hand-assembled from documented format 3.1.0 nodes (with illustrative
historical metadata). Building and invoking `audit-lean` does not require the
`lean/` proof oracle project or Mathlib.

**Differences from the former bundled checker.** Before the change that
[History](#history) records, Vastitas
compiled a vendored copy of nanoda_lib 0.4.31. The maintainer accepted the
toolchain's 0.4.19 without a parity gate. Known differences are findings, not
gates: 0.4.19 has no `stack_size_bytes` option and checks serially on the main
thread with the operating system's default stack, so a deeply nested but valid
export can fail closed with a stack overflow. Later upstream hardening
(quotients, recursors and projections) is absent until a Lean toolchain ships
it.

**Trust separation:**

- GitHub CI proof/axiom audit, independent `lean-kernel/` compilation,
  the public `check`/`build` checker and the constitutional CS/MS/CF proof
  obligations retain the **official Lean kernel** as the sole authority.
  The Planned Official mode
  still requires the official kernel; nanoda never satisfies it.
- nanoda checks a *supplied* proof term for independent diagnostic feedback.
  It does not generate a proof or elaborate Mathlib source itself.
- A future proof-carrying compilation path must bind the exported theorem,
  axiom environment and evidence to the exact accepted source/Core and
  generated artifact, then have the official kernel validate the relevant
  obligation. Merely passing a separately supplied export to nanoda does
  not provide that binding. [History](#history) names the issues.

## What is outside these claims

This section holds the theorems on storage, resource programs, numerical
operations and code generation, and it states what no theorem of the chapter
covers. Its theorems are about the public route and about
the storage and numerical components that this route uses. The last
subsection states limits of the retained Stage 0 theorems.

### Storage and resource programs

**Current route, its components and two internal entries.** The theorems of
`ResourceSource` and
`ResourceValueFlow` are about `ResourceSource.check` and about the public
entry point, which calls it. The other theorems of this
subsection are about the storage checker that it uses, with one exception.
The "exact decoder/checker certificates" of the internal resource IR are
those of the internal wire entries `Storage.Wire.check` and
`Storage.Functions.Wire.check`, in `StorageSafety.decoded_plan` and
`StorageFunctions.decoded_executable`. No entry point of `Main` calls these
entries; only regression and test modules do. The two theorems are about
retained compositions.

The [dense layout/preflight reference](storage/checked-storage.md#storage-layout-preflight) separates
byte bounds, alignment, write injectivity, native narrowing and loan conflicts.
Its Python regressions and successful-session receipts do not establish Lean
resource safety or authorize native check elimination. The linked document
states the pending all-access, exact-return and successful-branch soundness
obligations for the actual Ownership/Borrow Checker.

`StorageGemm` additionally proves facts about the actual internal GEMM resource
transition: input and accumulate initialization, reconstructed allocation subject,
output byte separation and initialized output bytes in its exact post-state.
It does not establish nominal endpoint/basis/metric typing, ideal multiplication,
floating-point accuracy, native no-read behavior or source/native refinement.
The [generated numerical runtime checks](internals/numerical-backend.md#native-gemm-adapter) provide separate
execution and cleanup evidence; the optional native package is not an oracle dependency.

The separate [internal resource IR](storage/checked-storage.md#storage-ir) has actual-checker
theorems in `StorageLayout`, `StorageRegions` and `StorageSafety`: all-cell
bounds/alignment/byte separation, footprint containment and initialization
entailment, normalized write/join meaning, and nonoverlap of distinct active
loans when either writes. `StorageLayout.all_accesses_at_element_boundary`
also connects the accepted layout to whole-element allocation offsets, including
16-byte complex elements; component ABI alignment remains a separate 8-byte
property. Initialization entailment includes bounded unions
of contiguous writes, branch intersections and separate padded columns.
`reach_sound`, `interval_sound` and `columns_sound` feed the actual
`initialization_bytes` theorem used by read/GEMM safety; `remaining_nodes` and
`checked_initialization_work_bound` relate the fallback work budget to the actual
bounded metadata traversal. `rejected_cell_uninitialized` is a converse for one
element: under a checked history, an element-aligned cell that the rectangular
path rejects has an uninitialized first byte. `uncoveredCell_uninitialized`
applies it to the cell that the explanation of a rejected read borrow names.
Acceptance depends on neither theorem, and the search of the explanation has
regression evidence only. These are logical-byte and arithmetic bounds, not
native memory or elapsed-time theorems. The kernel's `Storage.auditState_eq_indexed`
and `compatibleWith_eq_indexed` prove equality of the reconstructed indexed
implementation and the original predicates for every state, including malformed
ones. Lean uses those `csimp` equations for executable checking; the same reference
predicate remains the premise of the safety theorems. `Finite.firstIndex_lookup`,
`countIndex_lookup` and `Storage.AuditIndex.lineage_contains` connect actual hash
tables/sets to first-match lookup, exact multiplicities and bounded ancestry.
These equations neither eliminate repeated audits/replay nor prove a global
compiler work bound. The issue that reported the cost of the audit is closed
([History](#history)), and
[Resource checking work](storage/checked-storage.md#storage-functions--resource-checking-work)
describes the budget that bounds resource checking. Exact decoder/checker certificates start from an
empty logical environment. `StorageCodegen` proves that successful native-plan
lowering follows those actual transitions, has unique instructions for the same
input, and requires the rechecked schedule before returning code. The optional
native runtime has sanitizer and generated-executable regression evidence for
real/complex buffers, output preservation and failure cleanup. These results compose with the initial static resource source profile;
they do not extend pure-Core totality to mutable storage. Actual memory initialization,
allocator liveness, native cleanup and native refinement are not proved; C
performance comparisons remain pending. The [internal resource function component](storage/checked-storage.md#storage-functions)
adds actual call-slice replay, restored caller loans, unique live owned results
with declared initialized bytes, and checked probes for every source body.
Probes are separate from executable expansion and do not prove a universal
parametric contract; actual calls are independently checked again. The raw component does not change pure-Core semantics.
[The resource source](storage/resource-programs.md#resource-functions) composes the actual authority/Fn/dispatch
checker, independently resolved resource calls, every resource-body probe and exact
entry schedule. `VastitasOracle.ResourceSource` proves complete resource identities,
actual call provenance, original authority trace, typed totality of its returned
pure Core and closed logical entry resources. The public decoder/checker equations
of `public_input` refer to that same input: the request decodes to the
program, `ResourceSource.check` returns the certificate for it, and the
lowering equation of the program holds. `VastitasOracle.ResourceValueFlow` additionally connects
actual mixed-run slot typing and branch scope, exact source fragment/Core target
reconstruction, and demanded scalar returns after completed resource calls.
Both-arm resource acceptance and scalar typing are separate certificates; the
resource projection alone does not establish their operational equivalence.

### Code generation entries

**Current route.** The hypothesis of the theorems of
`VastitasOracle.EmittedProgram` is a successful `LLVM.Emission.check` with a
required entry, the kernel action behind `vastitas build`. They follow the
checked source to the module that this action prints. What the module computes
and which bytes it prints is the subject of
[Closed finite LLVM executables](#closed-finite-llvm-executables).
`ResourceSource.pure_entry_functions_total`, `pure_entry_main_total` and
`pure_value_functions_total` take the certificate `Checked` of
`ResourceSource.check`. The theorems of `StorageCodegen` are about the native
plan of a resource schedule.

`built_checked` decodes the request of a build, gives its accepted certificate
and identifies each stage up to the printed bytes: the lowering of the retained
Core functions, the execution phase and the LLVM module. `source_checked` states
that `ResourceSource.check` accepts the decoded program. `core_checked` states
that the Core checker accepts the module that the request lowers, with typed
declarations and bodies, dependency order and the main signature.
`retained_present` states that each retained function is a function of that Core
module and that a function which a retained body calls is retained too.

For a program without a resource entry, `pure_entry` identifies the printed
program with the certificate's `pureProgram.compiled` module, the executable
Core with its reverse passes compiled into Core, and with the observations of
the certificate, `checked.observations`. The program links neither the storage
runtime nor the runtime of the matrix products. `published_entry` states that
its entry is `main` of that module and that it has one output for each
observation. `pure_entry_total` adds that every function of the module has
typed, finite evaluation and that its `main` evaluates to an `Int`.
`pure_entry_compiled` adds the ledger of the compiled reverse passes.
`ResourceSource.pure_entry_functions_total` and `pure_entry_main_total` state
totality for `checked.pureProgram.executable`, the module before that
compilation, while `pure_value_functions_total` covers the value library of the
mixed path before it. `pure_entry_functions_total` and
`pure_value_functions_total` take a `Checked program requireMain`.
`pure_entry_main_total` takes a `Checked program true`, the certificate of a
check with a required `main`, and the hypothesis `program.entry = none`: the
program has no resource entry. No theorem states a result for a `main` that is a
resource function.

The label of an observation is presentation only. The kernel checks where each
observation stands and that its value can be displayed
(`ResourceSource.checkObservations`), and never reads the label. That the native
program writes each observed value once, in order, and exits with the status of
`main` is tested through native execution; the proofs end at the module.

For a program with a resource entry, `StorageCodegen.compiled_checked` connects
`Storage.Native.compile` to its exact original input and successful
`Native.audit`; `compiled_closed` extracts the checked transition run, final
audit and empty allocations/loans. `EmittedProgram.resource_plan` states that a
build compiled exactly the accepted entry schedule to such a plan.
`resource_closed` adds that the published function performs the calls of that
plan, with both arms of every branch. These theorems establish acceptance and
identify the exact inputs to native generation. Native heap and floating-point
refinement remain open.

`IndexedReverseCore.public_resource_compiled` states three facts for every
accepted request. The compiled module of the pure
program and the compiled module of the value library are the compilations of
their executable Core. Every entry of their ledgers resolves. Every function
of both compiled modules has typed, finite evaluation.
[Oracle theorems](#oracle-theorems) lists it with the other theorems on
compiled reverse Core.

### Numerical operations and runtime extents

**Current route and its components.** The theorems named `public_…` take
the `CheckedInput` of the public route. The theorems of
`ResourceRuntimeShapes` are about `ResourceSource.check`, which that entry
point calls. The other theorems of this subsection are about
the numerical, coverage and runtime-shape checkers that it uses.

**Static numerical receipt coverage.** On the public route,
`VastitasOracle.NumericalCoverage.public_action` proves that every GEMM,
diagonal adjoint and diagonal pairing at an actual address in the returned
storage schedule has a typed receipt with the same operation and declaration
environment. The address includes the enclosing branch arms and the offset
within the innermost arm. Repeated calls and identical instructions in
different arms each require their own occurrence. Network operations also
require their companion product receipts.

No receipt records a standalone diagonal scale, and the coverage audit refuses
a schedule that holds one in any arm (`standalone_scales`). A pairing replays
its scaled step only inside its compound action. The native code generator
emits a diagonal-scale instruction only for that action
(`StorageCodegen.lower_scales`), so the native plan of every storage program
that the LLVM preview accepts holds none
(`MidIRHeld.standalone_scale_excluded`).

`coverage` relates these occurrences with multiplicity and checks their order
against an independent traversal of the lowered source from the actual entry.
Each source site includes its function, lexical position and enclosing call
sites. `original_emission` and `full_slice` cover the entire certified expansion
at its physical addresses, including the loans around a vector evaluation and
the dependency check before a cached contraction. The symbolic runtime-shape
event schedule has its own realization theorems.

The [runtime-shape profile](storage/resource-programs.md#runtime-extents) adds universal guard-to-checker
proofs in `StorageShapes`: exact frame audits, each actual `checkAction`, the
instantiated `Storage.run`, and restored caller loans/allocations.
Its compiled frame audit and incoming-loan compatibility scan use reconstructed
finite indexes through `Shapes.auditFrame_eq_indexed` and
`Shapes.compatibleWith_eq_indexed`. These unconditional equalities retain the
reference predicates on malformed frames as well as valid ones; bounded ancestry
sets preserve first-match lookup and dangling-parent behavior.
`Finite.LoanChain.comparable` and `acyclic` establish the chain case for both
static and symbolic loans. The checker verifies the actual order, distinct
names and terminating root before using either lemma. Repeated audit and
call/probe work remains outside these per-frame equations.
`StorageShapeNumerical` proves acceptance by the actual nominal `checkProduct`
for the same maps and coefficients. `ResourceRuntimeShapes` connects those
results to public entry projections, declaration origins, live integral slots
and scalar returns after both resource components complete.
`StorageShaped` connects the guards with the tests that the program computes
([Resource entries in LLVM](#resource-entries-in-llvm)).
Shape results and floating scalar expression interfaces remain open.

The [numerical declaration profiles](linalg/maps-and-gemm.md#linear-implementations) use the same
complete declaration certificate. `IndexedSource.checked_implementation_contract`,
`checked_linear_base`, `checked_smooth_complex_base`, `checked_coefficient_unique`
and `checked_descriptor_is_affine` establish the actual accepted metadata
contracts. `ResourceSource.public_numerical_declaration` connects them to the
same decoded input and to the same authority checker. These are structural type
and provenance facts; by themselves they do not establish field/module laws,
linear object construction, public GEMM, floating-point accuracy or native refinement.

The [numerical-value compiler](linalg/maps-and-gemm.md#maps) has a separate
`StorageNumerical` certificate composed with that resource checker.
`accepted_profiles` derives each map endpoint's actual declaration contract.
`nominal_endpoints` preserves exact objects and basis identities.
`actual_loan_layout` binds the type to the live loan snapshot.
`exact_storage_check` connects it to the existing GEMM access/initialization
check. `actual_emission` binds the certificate to the exact emitted request
and resource transition. Public `ResourceSource` supplies its full accepted
declaration environment to resource probes and actual expansion.
`numerical_provenance` checks original caller scopes and independently resolved
profile references; `public_product_origin` binds each returned product receipt
to that same public input and accepted declaration environment.
`StorageGemm.coefficient_read_contract` and `coefficient_initialized_bytes`
recover live one-element read provenance, matching representation, initialized
bytes and output separation for an actual checked scalar loan.
`coefficient_output_bytes_disjoint` derives byte-level output separation from
that same checked loan.
`overwrite_has_no_beta_read` fixes overwrite's beta operand to absent;
`StorageNumerical.coefficient_emission` preserves requested alpha/beta in the
exact emitted GEMM. Explicit coefficients do not weaken accumulate's initialized
output requirement. These facts do not evaluate floating payloads or prove FFI
loads, BLAS results or native refinement.
For numerical inputs, `actual_input` records the actual accepted contract,
`input_space_identity` and `input_basis_identity` preserve caller identities,
and `input_map_reborrow` extracts unchanged endpoints/conjugation and the exact successful
borrow transition. `public_numerical_input_origin` ties these receipts to the
same accepted public declaration environment. These contracts have explicit
static dimensions; no universal claim is derived from synthetic probes.
`actual_owned_result` derives actual dependent result acceptance, exact endpoints,
initialized coordinates and the returned owned interpretation.
`owned_result_initialized_bytes` derives byte initialization from that same
post-body certificate. `owned_transfer` and `owned_input_transfer` retain the
exact accepted move and unchanged allocation/layout/endpoints under a fresh
owner. `ResourceSource.public_numerical_result_origin` connects those result
checks to the public request's accepted declaration environment. Callee-local
identities and outstanding loans cannot become owned results. These are logical
checker/transfer facts, not native heap or floating arithmetic proofs.

For [typed map transforms](linalg/transforms-and-metrics.md#dual-and-conjugate-spaces), `actual_transform` ties the
accepted operation to its original map, independently checked read reborrow,
full provenance audit and exact emitted schedule. `transform_storage` retains
the allocation, parent and physical layout. `dual_flags`, `conjugate_flags` and
`adjoint_flags` distinguish their coordinate operations. `adjoint_forms` recovers
the actual declared metrics, exact used bases, selected involution and identity
Gram requirements from the same certificate. `declared_metric` states the
checked nondegenerate-data contract. `public_numerical_transform_origin` connects
actual transform receipts to the declaration environment of the public request.
These are structural/source-checker facts, not ideal Hermitian-module laws or
native floating-point refinement. `TransformRegression` adds independent
provenance/metric/loan/flag mutations; public source tests execute scalar and
rectangular real/complex transforms, nested calls and owned materialized results.

For [vector evaluation](linalg/transforms-and-metrics.md#pairings), `vector_space` and
`vector_input_reborrow` retain actual profile/basis identity and the exact child
borrow, including conjugation. `actual_vector_conjugation` connects the selected
derived space/involution to the real resource transition. `actual_evaluation`
connects the exact accepted dual or Hermitian request to its emitted schedule
and successful replay; `dual_evaluation_types` and `hermitian_evaluation_form`
recover the actual corresponding bases and explicit identity Gram form.
`evaluation_preserves_interpretation` shows that the request inserts no extra
conjugation, and `evaluation_returns_inputs_and_scalar` states restored input
loans and initialized scalar output. The public origin theorems
`public_vector_conjugation_origin` and `public_evaluation_origin` bind these
receipts to the same accepted declaration environment. Native bit examples and
forged-IR regressions are separate evidence, not ideal-module or float laws.

General generative numerical result packages, broader runtime shape/scalar interfaces,
general dual/metric laws and native refinement remain pending. Activation freshness, scope and stale-view rejection are tested
by `NumericalRegression`; generated real/complex fixtures provide separate native
execution evidence. Raw internal GEMM operations retain only their resource
certificate and do not acquire nominal authority from this optional typed path.

The [finite two-map network profile](linalg/networks-and-packing.md#two-map-networks) is independently checked
by `Storage.TensorNetwork` before reusing the existing typed product and exact
GEMM emitter. `VastitasOracle.TensorNetwork.ports_used_once` derives exact single
consumption of every occurrence port. `admitted_bilinear_edge`, `output_boundary`
and `no_implicit_conjugation` retain exact bases, variance and ordered boundaries.
`same_input_plan`, `actual_lowering` and `public_network_origin` connect the actual
accepted graph to its deterministic emitted GEMM, resource transition and the
public checker's declaration environment. These do not prove tensor-category
laws, floating arithmetic or native refinement. `NetworkRegression` and public
source/wire/native tests cover nominal mismatches, duplicate/unconnected ports,
forged transforms, immutable reuse and nested calls. General networks and
structural nodes remain outside this two-occurrence profile.

### Reference models and internal checkers

This subsection states no theorem about a public checker route. The Graph
checker is an internal checker that no command reaches, and the reference
models are Python programs.

The internal [Graph crossing checker](verification/core-models.md#graph-crossings) has separate
profile/port/return audits and conditional structural rewrite theorems in
`VastitasOracle.Graph`. It does not extend these source/Core evaluation claims
to tensor syntax. Its categorical law provider, selected-method realization,
and bridge from `Graph.Core` to actual returned indexed terms remain pending.

The [Hilbert space design](hilbert-cauchy-completion.md) specifies Cauchy
completion, proof-carrying effective names and their quotient. Compilation and
Lean correspondence are Planned.

The [exact real ℓ² tail reference](reference/analysis-and-effects.md#l2-tail-reference) checks closed geometric
and reciprocal certificate rules with rational arithmetic in Python. Its
generator/environment/returned-record audits are reference tests only. The
document states the Lean analytic soundness goals and actual returned-Core
integration obligations; no Hilbert theorem, compiler acceptance,
completeness proof, or iterator memory-safety claim follows from those tests.

The [exact real-plane metric reference](reference/geometry.md#metric-reference) separately tests
metric-free polynomial differentials/cotangent pullbacks, selected constant
metrics and their musical maps. Exact inverse and real positivity checks are
distinct, and evidence retains the object/base/frame/basepoint/metric identity.
Its coordinate-change regressions and nominal-evidence audits are Python
reference results only; the document lists separate future Lean soundness and
same-returned-Core obligations. It adds no AD primitive or compiler acceptance.

The [polynomial first-variation reference](reference/geometry.md#variational-reference) compares the
linear epsilon coefficient of the expanded action with a separately computed
Euler–Lagrange integral plus oriented boundary terms. It checks actual variation
endpoint values and binds evidence to the complete independent polynomial
subject. These are finite Python calculations and mutation regressions; general
function-space differentiation, Lean soundness and the actual returned-Core
connection remain separate obligations. No implicit metric or gradient,
AD engine, integral-enclosure verifier or variational compiler feature is added.

One oracle module holds theorems beside a reference model.
[Finite pointwise Hodge reference](#finite-pointwise-hodge-reference) states
the theorems of `VastitasOracle.HodgeFinite`, which are about no construct of
the language.

### Source correspondence, evaluation order and native code

This subsection states what the theorems do not cover. Its statements on
Stage 0 and Stage 1 are about the retained compositions, and its last
paragraphs hold for every theorem of the chapter. The paragraph on resource
diagnostic wrappers states kernel theorems about a component of the public
route, the checker of resource functions.

The retained Stage 0 source-correspondence theorem starts at decoded core `RawModule`.
The full Stage 1 rewriting pass from decoded surface `Program` (or legacy
`RawProgram`) to that core does
**not** yet have a source-correspondence theorem. Finite selection tables and
actual target evidence are proved correct, and the entire resulting core is
proved well typed and terminating; this does not establish correspondence of
every rewritten source call or method body to its original generic syntax.

Resource diagnostic wrappers `Storage.Functions.atStatement_success`,
`atSite_success` and `atFunction_success` preserve the exact successful result
and state of their enclosed checks. Failed expansion carries function/branch
positions and operand identities to the public source renderer. These equations
do not verify the reconstructed source spans or prose; actual-source diagnostic
regressions assert positions and names across calls, branches and nominal errors.

These results do not verify lexing or parsing in either frontend, source-library composition, JSON
serialization or decoding, diagnostic spans, or the accuracy of diagnostic
prose. The core correspondence relation records elaboration into checked
syntax; it is not a separate operational-equivalence theorem for source text.

The retained legacy big-step semantics evaluates both operands of Boolean `&&` and `||`;
generated Lean uses short-circuit evaluation. The proved contract concerns
values and types in the pure, terminating Stage 0 core. It does not assert
identical evaluation order, execution traces, or resource costs. Nor is there
a proof that generated Lean source, Lean's compiler, generated C, the C
toolchain, linker, OS, and hardware preserve the denotation. Native regression
tests establish observed results for tested programs across that boundary.
Mathematical termination is not a bound on compilation or execution time,
memory use, or stack consumption.

The ordinary/smooth affine descriptors remain a restricted geometric core.
These results do not formalize all schemes or C-infinity schemes, prove
general geometric constructions, establish numerical accuracy, or certify
physical adequacy. The auxiliary coordinate interpretation is limited to the
stated zero/identity fragment. Later indexed declarations, abstract capabilities,
edit-authority transfer, resource ownership and finite numerical profiles have
their own checker/proof contracts described above and below. They are outside
these retained Stage 0 theorems. Implementation status and remaining extensions
are tracked in the README and the Stage 1 acceptance/completion ledgers.

## Validation

This section states no theorem of its own. Its first paragraph cites the
promotion theorems of `IndexedPromotion`. They are about a reflected module:
that this module equals the result of `ResourceSource.Wire.check` is a
build-time comparison, not a theorem, so they are about neither a route nor
a component. The rest of the section lists the regressions and the commands,
and says which regressions exercise the current route and which the
retained compositions.

The [promotion proofs and fixture](internals/checking-pipeline.md#promotion-proofs-and-fixture) document the arbitrary-input
numerical proofs in `VastitasOracle.IndexedPromotion`, reflection of the stdlib's
actual public `ResourceSource.Wire.check` executable Core, frontend-fixture
agreement, and the distinction between proof
statements and executable fixture/namespace/native checks. The reflection is a
trusted build step: an elaborator runs the checker, prints the returned module
with `reprStr` and elaborates the text, and a build-time `#eval` compares the
renderings. The theorems are about that reflected module; equality with the
checker's result is not proved from kernel-checked evidence.

Run from the repository root:

```sh
lake -d lean-kernel build vastitas-kernel
bash scripts/check_kernel_regressions.sh
lake build vastitas vastitas-check
lake test
lake -d lean build VastitasOracle
python3 -m unittest discover -s scripts -p 'test_*.py'
python3 scripts/check_boundaries.py
```

`TypeAuditRegression` is a retained old-Core build target: its executable checks forge
legacy checked terms directly, bypassing elaboration. They exercise invalid operand
and result annotations, variables, nominal identities, substitutions,
packages, symbol reuse, and dependency cycles. They also verify that the code
generator rejects forged modules carrying only the legacy annotation
certificate. These tests complement the logical soundness theorems.

`DispatchRegression` directly exercises the same finite checker used by the
backend, including product-order ambiguity, capability normalization,
ambiguity outside the callable domain, missing coverage, zero-argument facts,
invalid hierarchies, multiple inheritance, unresolved triple intersections
after pair repairs, complete triple repairs, permutations, and the 4096-key
boundary. It also checks that applicable losing methods and keys outside the
domain appear in the ground-body work list.

The function tests in `tests/` cover native higher-order composition, independent nesting, all Fn arities,
dispatch and multiple libraries, unused invalid bodies, changed diagnostic
spans, the 4096-instance limit and reachability after whole-module checking.

JSON acceptance is exercised directly through the public checker
`ResourceSource.Wire.check`. `IndexedWireRegression` checks the package
envelope: an accepted program, a library without `main`, a retired version,
the field `input`, a flat module, injected checked Core and owners, reserved
declarations, the capabilities of an implementation, lifted references, unused
bodies and foreign body fields. It pins each rejection by its code and
message. It also checks that the op, the capability and the `geometry_compat`
slot `dim` decode to the internal `.dimension`, and that the spelling
`dimension` of each is rejected.
`VastitasPublicTest.AuthorityRegression` checks the frontend's recipient
fixture `tests/fixtures/edit-recipients.json`, nested reborrowing and
transfer, an alias of the same package and a direct exclusive edit without
delegations or transfers. It checks parent suspension, inside-out
returns, recipient/region provenance, final footprints, old-owner revocation
and applied/unapplied/losing bodies under both check/emit
entry policies. All accepted cases evaluate the actual returned Core and
pass it to current code generation. The fixture is separate from the compiler
library; its package labels assert IR provenance, not filesystem authenticity.
`VastitasPromotion.IndexedRegression` supplies the numerical public-route cases.
The current indexed Core/function/dispatch/authority regression targets retain
their more detailed internal forged-IR cases. Keeping the old tests provides
additional coverage of retained APIs; it does not turn them into public-path tests.

Regenerate `tests/fixtures/edit-recipients.json` when its source changes:

```sh
VASTITAS_UPDATE_RECIPIENT_FIXTURE=1 lake test -- --file edit_authority --exact authority_ir_matches_public_checker_fixture
lake -d lean-kernel build VastitasPublicTest.AuthorityRegression
```

The integration tests in `tests/` exercise parsing and diagnostics, malformed raw IR,
semantic rejection codes, native execution, source libraries, implementation
limits, dispatch specialization and rejection, and preservation of existing
output artifacts on failure. The compiler CI jobs build and test on macOS and
Linux from a checkout without `lean/` or mathlib, including the direct kernel
regression targets. A separate job builds the proof oracle and audits its
axioms. Dependency-boundary checks prevent the normal compiler path from
acquiring a mathlib dependency.

The workspace observation job restores the 13 source-workspace archives before
replay and mutation tests with `python3 experiments/source_workspace/fetch.py --all`.
Their original manifests bind each release download to its byte count and SHA-256.
The latest source tree holds the manifests and summaries. A fresh shallow checkout
omits 616,677,342 bytes of ZIPs. Full clones that include earlier commits retain
the old blobs. [Retrieval and offline replay](https://github.com/MGYamada/Vastitas/blob/main/experiments/source_workspace/README.md#retrieve-a-retained-archive)

Other CI jobs retain their non-cone sparse checkout patterns. The pinned checkout
action selects `blob:none` when given those patterns. Its `filter` input would
override them. Compiler jobs retain a separate no-oracle allowlist. The retrieval
regression also checks which source-workspace ZIPs appear in the Git index.

## Package namespace acceptance

**Component of the current route.** The theorems on the resolver, the
reference audit and the namespace indexes are about namespace definitions that
the public route uses, and the `namespace_work_bound` theorem is about
the public route. The public decoder preserves the original namespace
provenance before the common indexed authority check.

`VastitasOracle.Namespaces` imports the actual `NamespaceChecker`
implementation. `reference_resolves` establishes
that each recorded reference resolves to its recorded target through the real
visibility/import resolver. `method_owner` requires a generic in the exact
referencing module; children and imports acquire no edit authority.
`alias_preserves_target` unfolds the actual import branch and proves that it
returns the original target. The reference audit uses the same resolver as
lowering; it does not independently specify name resolution. Correspondence
between the ledger entries and names emitted into the surface program is not
proved.

The kernel builds internal namespace indexes per namespace check and shares
them across lowering, binding checks, validation and reference auditing.
`indexed_owner_lookup` and `indexed_scope_lookup` prove equality with the
original list search/filter, including first-declaration behavior on duplicate
input. `first_index_matches_list`, `indexed_package_matches_list`,
`indexed_module_matches_list`, `indexed_import_lookup` and
`indexed_dependency_lookup` also connect package/module/import/dependency
tables to the original first-match list searches. Module lookup retains the
full package identity check. `rich_package_index` and `rich_module_lookup`
connect the indexed-source entry to the same reconstructed tables. No index is
accepted from wire IR. `alias_preserves_target` retains the original list-search
premise while unfolding the actual indexed resolver.

Active imports use a persistent ordered set. `active_import_key_injective`
preserves every package identity, module path and alias field;
`active_import_membership` equates the actual set's cycle test with the
previous list membership. `Namespace.AliasHit.resolves` ties each cached
unqualified alias to the original resolver at any diagnostic span in its exact
namespace and scope. `importWorkStep_exact` connects the import debit to
the actual remaining member budget. The public `namespace_work_bound`
theorem in `ResourceSource` connects each
accepted JSON request to its wire price and the sum of its body-pass
receipts. The receipts are those of the pure program's
passes and, for a program with resource functions, those of the passes with
their pure fragments. A program without resource functions uses the pure
program's passes for both (`ResourcePure.reuse`), so they run and count once.
These bounds concern logical work; they do not establish a
wall-clock bound. The long-chain cases in `tests/namespace_scaling.lean` cover
public check/build/execution, unused bodies, cycles, import sums across
modules, repeated queries in unused functions and output preservation.

`same_logical_owner_same_symbol` is congruence: equal owners have equal symbols.
The `Owner` structure contains package identity, logical module path and
definition name, but no source-file placement or alias spelling. This structural
fact is not a proof of filesystem-layout invariance. Injectivity of `encode`
and `Owner.symbol` is not proved; namespace validation checks that the actual
generated symbols are distinct with a separate runtime `Nodup` check.

`NamespaceRegression` checks aliases, duplicate owners, visibility, cycles,
unauthorized methods and forged reference-ledger entries through the namespace
tables, `validate` and `Authority.assemble`. `tests/namespaces.lean` checks them
on the public route, with malformed raw protocol metadata and unused invalid
bodies.
These regressions and `PairRegression` run in no-mathlib CI.

This does not prove filesystem loading/authenticity, full source namespace
syntax preservation, native toolchain equivalence, or general
abstract values. Package metadata identifies entries in the supplied IR graph; it does
not certify the bytes on disk. The general Stage 1 design remains incomplete.

## Finite abstract selector acceptance

**Component of the current route.** The theorems of this section are about
the hierarchy construction of `VastitasKernel.Abstract` and about a
`DispatchChecker.Family`, which every current route builds through
`Authority.assemble`.

`VastitasOracle.AbstractTypes` imports `VastitasKernel.Abstract`. The checked
hierarchy retains proof fields for the actual `hierarchyValid` and
`preservesBuiltins` predicates, the fixed four concrete keys, and the unchanged
capability fact function. `build_order_independent` proves that the actual
canonical-name/edge/closure construction is equal under permutations of the
type and membership declaration lists. `selected_nominal_target` connects the
actual family `checkWith` equation to the finite engine's selection theorem.
This is nominal order, not containment of current inhabitant sets.

For every module of an accepted protocol-10 request,
`ResourceSource.physical_selector_hierarchy` locates each abstract type and
scalar membership in the supplied physical source. The replay checks every
parent and target path at its byte span. The declaration inventory also
accounts for unused selectors. The assembled Boolean regression changes the
parent order in the source to select each of two contributed methods.
[Kernel and LLVM regression](https://github.com/MGYamada/Vastitas/blob/main/tests/llvm_preview.lean)

`Namespaces.membership_owner` establishes exact defining-module authority from
the independently re-resolved ledger; alias visibility follows the same resolver
as calls. `AbstractRegression` and `tests/abstract_types.lean` cover multiple
inheritance, same-inhabitant ambiguity, uninhabited declarations, limits, cycles,
builtin changes, aliases, unauthorized membership edits, raw IR tampering,
ordinary/Fn value-type rejection, and native execution. The source/core/native
and mathematical-geometry proof boundaries described above remain unchanged.

## Abstract method contract acceptance

**Component of the current route.** The theorems of this section are about
`Contracts` and about a `DispatchChecker.Family`, which every current route
builds through `Authority.assemble`. The last sentences of the section name
the route theorem.

`VastitasOracle.Contracts` imports the actual `Contracts` and `DispatchChecker`
definitions. The checker retains evidence that each expanded domain satisfies
its parameter selectors/capabilities, that every contract key belongs to the
actual callable union, and that the selected source result equals the contract
result. `contract_covered` composes those checks with the existing finite engine
soundness theorem: every contract key has its unique optimal concrete winner
and the required result annotation. Contracts are not candidate methods.

`expanded_key_iff` and `callable_key_iff` characterize the actual expansion
and union as membership propositions. `expand_order_independent` proves invariance under domain-clause permutation;
`effective_domain_order_independent` proves the actual canonical union invariant
under permutations of the base keys and validated contracts. Together with the
hierarchy construction and finite engine's method-permutation theorems, these
cover the order-independent components used for selection. They do not assert
that diagnostics have identical ordering, or prove all parser/lowering behavior.
These shared contract facts are used by the current indexed dispatch/authority
composition. The typing and totality theorems of
[Code generation entries](#code-generation-entries) hold for the checked Core
of every accepted program that declares contracts.
No theorem asserts native toolchain equivalence or mathematical properties of
uninhabited Variety/Manifold declarations. Compiler/runtime remain mathlib-free.

## Stabilization audits

This section states no theorem. It says how to run the axiom audit and
what the lowering benchmark measures.

Run the axiom audit of every kernel and oracle module with the build sequence in
[Run compiler, proof and native checks](development/validation.md); it needs every
kernel library root, executable and regression module built first.

`python3 scripts/benchmark_lowering.py` measures parameterized call chains. It
sends each program as the request of a flat unit at the schema epoch, as the
frontend writes it. On the local macOS host, three-run medians for a forward
chain of 2,000 / 4,000 / 8,000 functions were 0.161 / 0.458 / 1.645 seconds
without a lambda and 0.165 / 0.446 / 1.775 with one.
These are observations, not timing guarantees or a proof of total compiler
complexity. Native CI checks 20,000 functions with and without a lambda in its isolated
60-second kernel watchdog. The regular integration test runs the same graph shapes at 128 functions.

## Exact geometric references

The first two subsections describe Python reference models and state no
theorem. The theorems of the last one are about definitions of the oracle.

### Polynomial symplectic reference

This subsection states no theorem: the reference is a Python model.

The [exact symplectic reference](reference/geometry.md#symplectic-reference) separates subject
binding, alternation, exterior derivative and domain-qualified inverse checks
for polynomial 2-forms on `R^4` or `D(1+q1)`. It has executable Python regressions,
including same-determinant evidence replay and invalid global extension, but no
Lean soundness proof or connection to the actual accepted Core. Its S1–S6 proof
obligations and production bridge preserve Lawvere-first implementation and the
existing 8+1 division. It does not extend an acceptance theorem of this chapter.

### Rational SOS cover reference

This subsection states no theorem: the reference is a Python model.

The [SOS cover reference](reference/analysis-and-effects.md#sos-reference) independently checks exact rational
polynomial identities, permutation-qualified LDL^T factors with zero pivots, and
a strictly positive rational lower bound for real-polynomial cozero covers.
It shares arity-aware sparse polynomial arithmetic with the symplectic reference
while preserving that consumer's four-variable contract. Tiny rational mutations,
false covers with PSD residuals, wrong orders/domains and floating-point evidence
have executable rejection regressions. SOS1–SOS4 and Core1–Core3 are **pending**
Lean soundness and actual-returned-Core obligations. This Python-only experiment
does not extend any public acceptance theorem or complete the issues that
[History](#history) names.

### Finite pointwise Hodge reference

The seven theorems of `VastitasOracle.HodgeFinite` are about definitions of
that oracle module. They are not about the compiler, and no route of the
kernel reads the module.

The module defines the star on basis forms with integer coefficients, for
oriented Euclidean three-space and for Minkowski four-space with the
signature (−, +, +, +). `euclidean3_defining_basis` and
`lorentz4_defining_basis` state the defining identity of the star, the wedge
of a form with the star of a form equals their pairing, on every pair of
basis forms: 1-forms in rank three and 2-forms in rank four.
`euclidean3_square_basis` states that the star twice is the identity on the
basis 1-forms of rank three, and `lorentz4_square_basis` that it is minus
the identity on the basis 2-forms of rank four.
`euclidean3_reversed_square_basis` states the square law for the reversed
orientation. `lorentz4_tdx_sign` and `reject_euclidean_twoform_sign` fix one
sign of the Minkowski star and exclude the Euclidean sign. Each proof is a
kernel reduction (`decide +kernel`).

These theorems state nothing about forms with other coefficients, about a
smooth or scheme-theoretic Hodge operator, about a source construct or
about native code. The
[Hodge reference](reference/geometry.md#hodge-reference) describes the
Python model, which is a separate program.

## Edit authority acceptance

**Component of the current route.** The theorems on `Authority.assemble`,
its trace and its footprints are about the authority assembly that the
public route runs through `Indexed.AuthoritySource.checkProgram`.

`VastitasKernel.Authority.assemble` supplies the authority assembly used by
the current indexed public composition, with nested loans and transfers. It imports the namespace, contribution-lowering, final dispatch and
unapplied-body mechanisms from the existing compiler. Its `TransitionAllowed`,
`StateValid`, `ChainValid` and `HistoryValid` propositions are defined separately
from `step`; acceptance audits every prefix. `DeclarationsCorrespond` compares
complete reconstructed declarations and reference provenance with the prepared
records. The final executable surface is assembled from those same bodies.

`VastitasOracle.Authority.runTrace_sound` connects successful execution to the
declarative trace. `assembled_trace` and `assembled_state_valid` give exclusive
leaf editing, valid ownership histories and returned loans. The reborrow,
application, return and transfer theorems establish explicit delegation,
contained regions, suspended parents, inner-first return, current-owner
authority and preservation of complete contribution records. A transfer changes
the editor, not the canonical definition identity. `applied_region_contained`
and `final_winner_authorized` connect final winning footprints to every ancestor
region. Membership and abstract-contract authority continue through the existing
exact-defining-module namespace audits.

No claim is made that an Open intermediate family is executable.

The accepted assembly also carries `Assembled.blockTargets`: the kernel
resolves each grant, delegation, transfer and contribution against the family
of the next seal in the same trace. On the public wire,
`VastitasOracle.ResourceSource.structured_assembly_trace` connects the entry
file and byte offset in the request to the events used by the authority
checker. Lean scans the text and compares every edit command with the wire
record. Expanding the commands gives the same implicit labels, grouped
applications and closing-brace spans as the trace from the empty state to
the assembled state. File acquisition, the assignment of offsets across
files and parsing declarations outside the edit grammar remain frontend
premises.

`AuthorityRegression` is an additional target in the shared regression script.
It exercises the acceptance of `Authority.assemble`, forged parent
links/regions/recipient records and invented histories. `EditRegression`
runs edit assemblies through `Authority.assemble` and the declaration
correspondence of `Edit.prepare`. `tests/edit_borrowing.lean` covers edit
source packages, tampered edit requests, alias replay, exclusive loans,
owner suspension, Open repair, final footprints, losing and unused bodies,
changed hierarchies and contracts, and native execution. `tests/edit_authority.lean`
covers source and wire paths, native execution, alias replay, transfer before
or after borrowing, retained grants and Open obligations, repaired ambiguity,
invalid bodies, final footprints and immutable membership/contract authority.
The regression target runs without mathlib; the oracle and axiom audit remain
separate. The trust boundary still excludes parsing, JSON decoding, input
authenticity and native/backend equivalence. This is edit authority, not storage
borrow safety or a claim to have implemented all eight domain checkers.

## Indexed declarations, bodies and public acceptance

This section holds theorems of all three kinds, and each subsection says
which. The theorems about the public route are in
[Dispatch over indexed bodies](#dispatch-over-indexed-bodies) and
[Indexed term, function and checked-program evaluation](#indexed-term-function-and-checked-program-evaluation).

### Declarations

**Component of the current route.** The theorems of `IndexedSource` are
about the declaration certificate `Source.CheckedDeclarations`, which
`Indexed.AuthoritySource.checkProgram` builds for every program.

`VastitasOracle.IndexedSource` connects internal unresolved declarations to
the actual namespace resolver and `Indexed.Core.Declarations` audit. Its checked
record is indexed by the same input package/module program and retains the
exact lowering equation. Output IDs originate in the enclosing input package
and logical module; reference ledgers are independently re-resolved with real
visibility/import checks. The proved output contracts include complete finite
domains, package cases and the closed primitive registry. This is declaration
acceptance only: it does not certify function bodies, scalar dispatch, edit
assemblies, the public decoder or source-term translation. One
native fixture of `scripts/check_indexed_native.sh` uses this exact resolved
declaration environment.

### Type elaboration adapter

**Retained composition.** The theorems of `IndexedSourceTypes` are about the
internal type-elaboration certificate `CheckedDataType`. No entry point of
`Main` builds it; kernel regressions do. The routes run `elaborateDataType`, which the lowering inside
the certificate also calls, through `Source.Bodies.type`.
`local_argument_exact` is a component theorem: it is an equation on
`resolveTypeArgument` with no certificate among its hypotheses, and
`elaborateDataType` reaches `resolveTypeArgument`.

`VastitasOracle.IndexedSourceTypes` connects internal type elaboration to the
same declaration certificate, raw annotation, requesting scope and supplied
Core bindings. Its exact-lowering and uniqueness theorems prevent replacing
that output with a type from a different context. `local_argument_exact`
follows the actual variable lookup, and `local_index_from_binding` shows that
elaboration invents no local index, including within non-geometric families.
The checked type satisfies the actual Core validity and scope predicates.
Execution/freshness of arbitrary input bindings, source body elaboration and
the public function/dispatch/authority composition remain outside these claims.
A native fixture uses the elaborated dependent function type.

`IndexedSourceBodyRegression` runs data-function source bodies through
`FunctionSource.Compiler.checkProgram`, described in the next section, and
standalone native fixtures generate code from them.

### Function values and specialization

**Component of the current route, and a retained composition.** The
theorems that take a `CheckedPass` are about the shared pass
`Compiler.checkPass`, which `Indexed.AuthoritySource.checkProgram` runs for
the audit Core and for the executable Core of every route. The theorems that
take a `CheckedProgram` of `FunctionSource.Compiler` are about the internal
Fn adapter `FunctionSource.Compiler.checkProgram`, which no command reaches:
`pipeline_reconstructed`, `both_passes`, `source_body_checked`,
`lifted_definition_checked` and `lambda_scope`.
[Authority over indexed bodies](#authority-over-indexed-bodies) states
`both_passes`, `lambda_scope` and the body-coverage theorems of
`IndexedAuthority`, for the checker that the routes call.

`VastitasOracle.IndexedFunctions` adds structural acceptance for the internal
Fn adapter. `pipeline_reconstructed` connects the actual declaration input,
lambda lifting, signature preparation and both separate lowering passes.
`both_passes` establishes Core typing for the same returned audit/executable
modules. `source_body_checked` and `lifted_definition_checked` cover every input
function and lambda, including unused higher-order bodies. `lambda_scope`
includes type-index free names and the shadowing ban. `target_signature_exact`,
`executable_target_concrete`, `function_origin`, `emitted_call_origin` and
`source_call_resolves` extract the independent static-target, origin and namespace
audits. `emitted_call_exact` retains exact requested-key correspondence for the
executable pass. Audit-only template reuse records both the original requested
key and the emitted origin; `emitted_call_probe_renaming` and
`probe_renaming_aliases` establish the independently checked positional
bijection, and `reused_input_return` preserves the exact caller argument when
the template returns an input Fn. Separate receipts check local-result freshness
against the template result and caller inputs; the actual lowering equation
retains the fresh-name counter and repeated-request cache. These structural
facts are not a source-specialization equivalence theorem.

`static_target_data_abi` identifies an executable static use with its
concrete definition. The data parameters and result agree with its Core ABI,
including each finite Hom's category and endpoints. The separate body audit
type-checks the body under a formal parameter for the callback result. This
also works when its Hom fiber has no arrows. Executable calls retain only the
declared data parameters.

`static_target_excludes_stdio` shows that every concrete static `Fn` target
in either checked pass excludes action builders and stream callbacks.
Their data signatures alone cannot authorize an ordinary function value.
[Standard IO](language/programs.md#standard-io) output order and exit
status have native regression tests. The Monad laws in
`monad/proofs/StdIO.lean` concern a state model. Relating the execution of
a compiled source action to that model remains open.

An accepted finite table retains the resolved declaration ID of each input
and the output. `VastitasOracle.FiniteTables.checked_table` extracts its check
from the returned declaration environment; `rows_total` and `lookup_total`
show uniqueness on every admitted key and membership in the output carrier.
A dependent composition table covers precisely the ordered pairs `(g, f)`
with `src(g) = dst(f)`. A named category instance must select a declaration
whose kind is the finite category schema. `checked_category` in
`VastitasOracle.FiniteCategories` extracts the endpoint, unit and
associativity checks for every composable pair and triple; `unit_equations`
and `associative_equation` give the corresponding lookup equalities.
For a concrete public `Hom` type, `core_literal_typed_iff` identifies Core
literal typing with membership in the selected endpoint fiber.
`plan_atKey_composition` connects the executable lookup plan to the same
category's composition row. `VastitasOracle.FiniteLookup.dense_refines`
identifies the generated dense lookup and its bounds checks with nominal
lookup for every list of input ordinals.

`VastitasOracle.FiniteFunctors.checked_functor` proves that both paths in
each endpoint, identity and composition diagram return the same tag. The
composition equation covers every composable ordered pair in the source
category. `VastitasOracle.ResourceSource.public_finite_functor` obtains
that result from the declaration environment of the accepted wire request
and carries its revision check. For a named transformation, `public_finite_nat_trans` yields the component
endpoint and naturality equations for every source arrow. For a named Monad,
`public_finite_monad` yields the identity and squared functor actions, both
unit equations and the associativity diagram of the selected transformation
tables. These public theorems operate on the declaration environment and
revision returned by the checker. The finite-model specification records the
scope of each theorem. [Finite models](spec/compiler-ir.md#compiler-ir.finite-models)

The public Fn composition also checks converse call coverage against the actual
returned Core. `coreCallEdges` traverses every body, including both branches,
and pairs each target ID with its caller's specialization key. A reconstructed
count table must match the emitted-call ledger in both directions; duplicate
caller keys are independently rejected. `caller_instances_unique`,
`core_call_count`, `core_call_recorded` and `core_call_exact` connect every
actual call and its multiplicity to the recorded caller and exact executable
target origin. Dropping a repeated call's record cannot pass merely because
another matching record exists. This is structural correspondence of returned
Core calls and checked records; it does not prove source evaluation preservation
or completeness of the separate ordinary-source `CallReference` ledger.

`checked_elaboration_budget` connects the actual reconstructed pass and its exact
returned Core to the independently checked 1,000,000-unit work-counter bound.
`FunctionSource.WorkBudget.charge_exact` proves exact accumulation without
overflow or a discarded charge. Source preflight includes every expanded body;
each actual specialization consumes work again in its separate pass, while a
memoized instance does not. This is the syntax/binding-slot admission policy in
[Function specialization](internals/checking-pipeline.md#function-specialization), not a time-complexity theorem or a bound on namespace and
resource-plan work. The all-body coverage and exact Core audits still run for
every accepted input. Overspent receipt mutations and public check/emit/build
regressions cover aggregate families, unapplied contributions and concrete Fn
specializations; rejecting a large program supplies no proof of its semantics.
Coverage cannot be replaced with a list of executable winners or probes
reused as executable targets. `IndexedFunctionRegression` includes scalar/Fn
forwarding chains, alias patterns, forged reuse receipts, unused-body rejection
and unchanged specialization limits; source tests also check, build and execute
the 90-wrapper examples. The earlier standalone native fixtures remain.
These statements do not prove source
operational correspondence, typed termination, dispatch/edit composition,
public acceptance or correctness of the native toolchain.

### Dispatch over indexed bodies

**Current route, a component and a retained composition.**
`CallCoverage.resource_wire` is about the current route. The theorems that take a `CheckedPass`, and
`dispatch_target_iff`, are about the shared pass that every route runs. The
theorems that take a `CheckedProgram` of `DispatchSource` are about the
internal rich-method adapter `DispatchSource.checkProgram`, which no command
reaches: `applicable_expansion`, `applicable_body_checked`,
`source_body_checked` and `lifted_definition_checked`.
[Authority over indexed bodies](#authority-over-indexed-bodies) states the
corresponding theorems for the checker that the routes call.

`VastitasOracle.IndexedDispatch` connects the internal rich-method adapter to
that same Fn/Core path and the existing finite dispatch checker. The actual
family certificate retains `Dispatch.checkWith` acceptance and fulfilled scalar
contracts. `applicable_expansion` and `applicable_body_checked` cover every
applicable method/key, including nonwinners and keys outside the callable domain;
an independent expansion check and full audit coverage prevent dropping them.
`source_body_checked` and `lifted_definition_checked` cover original functions
and lambdas. `dispatch_call_selected` derives the independent `Dispatch.Selection`
relation from the actual generic resolution, domain/winner and exact source
specialization. The reconstruction theorem retains the same input, headers,
rich method bodies, expanded definitions and returned Core passes.
`IndexedDispatchRegression` and native fixtures exercise the composition. Edit/authority
envelopes remain rejected. Public acceptance, whole-term typed evaluation and
native refinement are still outside these structural guarantees.

`DispatchCall` additionally records the caller specialization and emitted Core
target ID. `dispatch_target_iff` characterizes generic targets using the actual
origin array and reconstructed method/key definition table, independently of
receipt flags. `core_dispatch_call_count` and `core_dispatch_call_recorded`
prove converse occurrence coverage for those actual Core calls.
`core_dispatch_call_selected` connects each to the independently selected
method and exact emitted origin; `dispatch_caller_scope` checks the calling
body's scope. A family reference can cross scopes at a monomorphic `Fn`
type. The checker keeps the scope and path at which that reference resolved
separately from the scope of the caller. `family_reference_resolves` covers
even unused family bindings. `family_coercion_selected` relates the parameter
types of a monomorphic `Fn` to the admitted key and selected definition.
These checks run in both the audit and executable passes,
including the authority composition used by public protocols. Regressions
delete, duplicate and alter records and cover repeated calls and both branches.
`CallCoverage.resource_wire` applies the count, origin and winner facts
directly to the exact returned Core of a public request, including both
ordinary and resource-fragment passes. Matching
is by caller specialization and emitted target with multiplicity; it does not
assign distinct source locations to otherwise identical edges.
The static numerical schedule has a separate positional coverage theorem,
`NumericalCoverage.public_action`, described above.

### Authority over indexed bodies

**Component of the current route.** The theorems of `IndexedAuthority` take
the certificate `CheckedProgram` of `Indexed.AuthoritySource.checkProgram`.
Every entry point of `Main` calls this checker, and the certificate of each
route holds its result.

`IndexedAuthority.both_passes` states four facts about the two Core modules
of the certificate. The audit Core is a typed module. The executable Core is
a typed module. The functions of the executable Core are in dependency
order. The executable Core satisfies the entrypoint contract for the
`requireMain` of the check.

`IndexedAuthority.lambda_scope` states `FunctionSource.ScopeSafe` for every
lambda in the bodies of the program's functions, of its methods and of the
methods of its contributions. The lambda has a callable signature. Each name
that its signature uses and each free name of its body is one of the
checker's builtin names or resolves through the namespace resolver from the
scope of the declaration that holds the lambda. No parameter and no binder
of the lambda's own blocks has the name of a binding of its enclosing
lexical context. The statement does not cover a lambda in a `value` block of
a resource function. The kernel checks
`FunctionSource.ScopeSafe` for those lambdas in `ResourcePure.validFragments`
and keeps the result in the certificate field `values.fragmentHeaders`. No
oracle theorem states that result.

`VastitasOracle.IndexedAuthority` connects rich contribution bodies to the
actual `Authority.assemble` certificate. `authority_trace`, `applied_authorized`
and `final_footprints` retain the existing independent loan/transfer/history and
all-key winning-footprint guarantees. `lifted_owner_and_scope` separates
canonical definition identity from the contributor's lexical scope.
`applicable_expansion`, `instance_body_checked`, `seed_body_checked` and
`lifted_definition_checked` connect the complete source/specialization/lambda
set to typed functions in the actual audit Core, including unapplied bodies.
`executable_excludes_unapplied` checks every returned executable origin and
its lambda origin against the unapplied set. Reconstruction equations retain
the same assembly, original bodies, discarded-audit headers, lifted definitions
and both Core outputs. The compiler also independently rejects unapplied static
targets. `IndexedAuthorityRegression` and native fixtures exercise these checks.
Public decoding, whole-term semantics, stdlib migration and native
refinement remain separate; synthetic header bodies are never certified as
the contribution implementations.

### Declaration audits, packages and the Core audit

**Component of the current route, and retained wrappers.** The kernel
theorems `validEnvironment_iff` and `validApplication_iff`,
`inheritance_acyclic` and the theorems of `IndexedCore` are about the
declaration audit and the Core audit `Indexed.Core.Typing.checkModule`,
which the shared passes and the code generator run. The other theorems of
this subsection take a certificate that only a wrapper builds.
`checkEnvironment_input` and `checkApplication_input` have an acceptance by
`checkEnvironment` and by `checkApplication` as their hypothesis. The
theorems of
`IndexedPackages` and `IndexedPrimitives` take `CheckedPackageShape`,
`CheckedPackagePayload`, `CheckedPackageOpening` and `CheckedPrimitive`. No
entry point of `Main` calls the wrappers that build these certificates;
kernel regressions do. Each certificate holds the acceptance equation of a
validity function, and the routes evaluate all of these functions except
`validPackageOpening`. The declaration audit runs `validEnvironment` and,
for each case of each package declaration, `validPackageShape`. The Core
audit runs `validPackagePayload` for each `pack` node and `validPrimitive`
for each primitive call, and the elaboration of bodies also runs
`validPrimitive`. No theorem builds a wrapper certificate from an accepted
program. `IndexedCore.typed_primitive_contract` and
`typed_package_association` state the primitive contract and the payload
contract of a typed Core node. The Core audit checks `unpack` by its own
rule, so the theorems on `CheckedPackageOpening` (`opening_witness`,
`opening_fresh`, `reopening_distinct` and `opening_field_scoped`) are about
a retained composition.

`VastitasOracle.Indexed` exports the kernel theorems `validEnvironment_iff` and
`validApplication_iff` of `IndexedAudit`, which relate the actual kernel
algorithms to their independently
stated logical judgments. Checked applications retain the same checked
environment; `checkEnvironment_input` and `checkApplication_input` identify the
exact original input. `inheritance_acyclic` rules out every nonempty chain of
class-parent edges from a declaration to itself. Scope traversal and global/family
identity preservation are also proved for these internal records.

These declaration-only lemmas are prerequisites for the public checker, not its
entire acceptance theorem. The public route uses the common indexed
source checker and returned Core. See [the indexed checker](internals/indexed-checker.md#indexed-declaration-foundation)
for exact checks and [migration acceptance](internals/indexed-checker.md#finite-geometry-migration-acceptance) for the complete
source/namespace/primitive/existential/Core evidence map.

The internal package/primitive extension is proved in
`VastitasOracle.IndexedPackages` and `VastitasOracle.IndexedPrimitives`. Its checked
records preserve the same environment, package contract, allocation context,
operands and result. Package proofs cover exact field association, only bound or
global free references, freshness and distinct reopening. Primitive proofs cover
closed binding validity, complete-domain capabilities, fresh construction,
composition endpoints and application test-object preservation. The
kernel cases of `IndexedPackageRegression` and `IndexedPrimitiveRegression`
exercise these audits directly. The propositions concern internal
type annotations; the internal Core layer below connects them to actual terms.
The common source checker and the evaluation theorems below compose these
contracts with actual accepted terms.

`VastitasOracle.IndexedCore.checkModule_acceptance` proves exact input identity,
complete module typing (including every body and declaration), actual call-graph
dependency order and the entrypoint contract for `Indexed.Core.Typing.checkModule`.
Consequences cover unique allocation serials, scope escape rejection, ascription,
dependent call substitution and the primitive/package associations of typed
terms. The executable decision procedures use constructive checker equivalences
in `IndexedAudit` and `IndexedContractAudit`, also exported by the existing oracle
modules. No frontend-selected signatures or dependency graph enter this theorem.

The internal generator repeats the audit, emits native Lean functions and imports
only `IndexedRuntime`. The structural regressions of `IndexedCoreRegression` and standalone
native fixtures run without mathlib. This structural theorem alone is not a source
acceptance, typed evaluation or native equivalence theorem. The public acceptance
and program evaluation results described here compose with it; native equivalence
remains unproved. See [the indexed checker](internals/indexed-checker.md#indexed-declaration-foundation).

### Legacy translation

**Retained composition.** `LegacyIndexed.check_acceptance` is about the
retained translator `LegacyIndexed.check`, which no command reaches: only its
regressions call it.
The last paragraph of the subsection is about components: the signature
table of the Core audit and the distinctness check that the audits share.

`VastitasOracle.LegacyIndexed.check_acceptance` connects the exact legacy input
to the actual translated indexed module, with complete typing and actual
dependency order on both sides. This retained internal API is a structural
association theorem, not evaluation preservation or the current public path.
Existing legacy source/evaluation theorems remain about the old Core and runtime;
translation semantics and native equivalence remain unproved.

Indexed signatures use a once-per-module hash table. The oracle's
`IndexedSignatures` lemmas establish actual member/absent/target correspondence.
The shared constructive `Finite.distinctFrom_iff` and `Finite.distinct_iff`
connect the linear hash-set audit to mathematical list distinctness; the existing
legacy distinctness soundness theorem uses this same implementation.

### Primitive and package semantics

**Semantics of Core.** The theorems of this subsection are about the Core
evaluator `Indexed.Core.Semantics` and the evaluators of the primitive
registry. No entry point runs the Core evaluator: it is the semantics on
which the evaluation theorems of the routes are stated.

The first indexed evaluation fragment is in `VastitasOracle.IndexedSemantics`.
It imports the actual Core semantics and proves domain upcasts, reference
denotation and world-extension lemmas.
`VastitasOracle.IndexedPrimitiveSoundness` states the two semantic obligations
of one registry entry as the structure `Sound`, on the entry's own shape,
validity contract and evaluators. Typed totality: an accepted call on typed
operand values evaluates to a value of the checked result type. The world
after the call keeps every prior binding and differs from the old one only at
the brand an allocating call binds (`descriptorWorld`). Runtime erasure: a
successful logical evaluation erases to the erased evaluator on the erased
operands. Each binding proves its own instance in the module of its totality
lemma: `descriptor_sound` … `relativeCartesian_sound` in `IndexedSemantics`,
and the smooth, fiber and metric instances in `SmoothPrimitives`,
`SmoothFibers` and `SmoothMetricForms`. An instance with listed operands reads
the binding's operand list off its registry shape with the shape lemma of
`VastitasOracle.IndexedAssociations`. It applies the binding's totality lemma
through `Sound.ofBinding` (the `IndexedSemantics` instances, whose totality
lemmas state the world after the call) or `Sound.ofPure` (the smooth, fiber
and metric instances, none of which allocates). It proves erasure by
computation on the matched operands (the tactic `erase_matched`), by a case on
the global object that `global` and `origin` look up, or with the erasure
lemma of a variadic binding (`intPoint_erasure`, `smoothPoint_erasure`,
`fiberVector_erasure`). The two evidence bindings have no totality lemma: their
instances follow from `relativeIso_association` and
`relativeCartesian_association` and from their `none` evaluators.
`registry_sound` dispatches to the instances by constructor, one case per
constructor. `primitive_total_and_typed` is its corollary and covers every
closed registry binding.
[Primitive registry evidence](#primitive-registry-evidence) lists the
modules and tests that cover every registry entry.
`checked_primitive_semantics` and
`core_primitive_semantics` connect it to the real primitive checker and a real
typed Core node. Typed runtime arguments and constructor-slot freshness are
explicit premises, not inferred from an unrelated certificate. Composition's
shared middle reference denotes the same runtime object on both sides.

`primitive_runtime_erasure`, the other corollary of `registry_sound`, connects
successful logical registry evaluation to the minimal runtime operations. The bounded Core evaluator and the
regressions of `IndexedSemanticRegression` test the same source-independent fixtures as native generation, but
are not whole-program proofs. The term/function/program theorem below supplies
typed total evaluation, dependent-call transport and allocation freshness from
the actual module audits. Legacy translation and generated native code still
need their correspondence theorems. The operation lemmas do not
extend the retained legacy whole-program theorems to the indexed backend.

`VastitasOracle.IndexedSubstitution` proves validity under reference maps that
preserve object types, and connects valid package templates and fresh serials to
the real `openPackage` audit. These reference-map lemmas are proof helpers, not
additional admitted call substitutions or authority operations.
`IndexedPackageSemantics` proves runtime-field transport by the bound template,
including global witnesses, explicit globals, token indices and ordered fields.
Its `core_pack_semantics` and `core_opening_semantics` use the exact declaration
lookup and association of actual typed Core nodes. Runtime operand typing and
fresh dynamic slots are explicit premises. The kernel regressions of
`IndexedPackageSemanticRegression` and
native fixtures support that operation-level increment; the later
program theorem below composes it through lexical bodies and activations.
Backend refinement remains a separate obligation.

### Primitive registry evidence

**Component of the current route.** The theorems of this subsection are
about the closed primitive registry, whose entries the checker of every
route reads, and about the evaluators that those entries define.

The theorems and tests of this section cover every binding of the closed
primitive registry: the Stage 1 and Stage 2 bindings, and the smooth, fiber,
tape and metric bindings and the step bindings of
[compiled reverse Core](#compiled-reverse-core) (`smoothApply` and
`cotangentJacobian`) of
[Smooth affine geometry and reverse pullbacks](#smooth-affine-geometry-and-reverse-pullbacks).
The two modules of the table are Proved (oracle): mathlib-free modules of
`lean/VastitasOracle/` that `scripts/audit_axioms.lean` audits. Names are
relative to `VastitasOracle`.

| Module | Theorems | Statement |
| --- | --- | --- |
| `IndexedPrimitiveSoundness` | `descriptorWorld_pure`, `descriptorWorld_allocating`, `Sound.ofBinding`, `Sound.ofPure` | The structure `Sound` states the obligations of one registry entry on the entry's own shape, validity contract and evaluators. Typed totality: the world after a call is `descriptorWorld`; an allocating entry binds the returned object to the result's brand, any other entry leaves the world unchanged. Erasure: the logical evaluator erases to the erased one. `Sound.ofBinding` builds an instance from a binding's totality and erasure lemmas. `Sound.ofPure` builds one from the same two lemmas and a proof that the binding does not allocate, when the totality lemma leaves the world unchanged |
| `IndexedDescriptorDemo` | `directionalDerivative_shape`, `directionalDerivative_association`, `directionalDerivative_total`, `directionalDerivative_sound`, `directionalDerivative_outcome`, `directionalDerivative_world`, `directionalDerivative_erasure`, `directionalDerivative_run`, `directionalDerivative_run_arity`, `wireArgument_kind`, `familyPrimitive_wireForm`, `directionalDerivative_wireForm`, `directionalDerivative_unregistered`, `directionalDerivative_rejected`, `directionalDerivative_reverseSound` | A hypothetical directional derivative, a `PrimitiveDescriptor` value that the registry does not contain, has its `Sound` instance, proved from the structure's fields and not through `Sound.ofBinding` or `Sound.ofPure`. An accepted call on typed operand values evaluates by the value's own evaluator to a value of the checked type, leaves the world unchanged and erases to the erased evaluator. Its erased evaluator is that of the runtime calls of `differential` and then `fiber_pairing`, and it has no value for another operand count. For every primitive family, a form that `Wire.familyPrimitive` accepts has the family's `op` and its field names and kinds, in wire order. The trusted decoder `Wire.primitive` rejects the value's `op`, which no family of the registry has. Its derivative rule is `none`, so its `ReverseSound` holds trivially |

`IndexedSemantics.registry_sound` dispatches by constructor to the `Sound`
instances of the Stage 1 and 2 bindings in `IndexedSemantics` and to those of
the smooth, fiber and metric bindings in `SmoothPrimitives`, `SmoothFibers`
and `SmoothMetricForms`, and to those of the two step bindings in
`SmoothJacobian`; `IndexedSemantics.primitive_total_and_typed` and
`IndexedSemantics.primitive_runtime_erasure` are its corollaries.
`SmoothJacobian.registry_reverse_sound` proves for every entry, by one named
case per binding, what its derivative rule promises (`ReverseSound`).
`IndexedAssociations` states what each binding's registry shape amounts to: the
association of each callable binding, the operand list of each binding with
listed operands, that the evidence bindings have no association, and that the
descriptor binding is the one whose entry allocates (`allocates_iff`). The
`Sound` instances and the bridge destructure those statements instead of the
shape itself. The proofs of `IndexedValueSafety.primitive_frame` and
`primitive_fresh` test `PrimitiveBinding.allocates`, through
`primitiveWorld_pure`, `primitiveWorld_allocating` and
`Shape.result_of_allocates`, and name no constructor.
`SmoothReverse.core_outcome` has the premise that the binding is not a
`descriptor` binding. Its proof derives from that premise, through
`allocates_iff`, that the binding does not allocate. The Stage 2 statements
`validAffine_sound`, `presented_not_descriptor` and
`sealed_families_exclude_presented` are unchanged.

The kernel module `IndexedDescriptorExample` defines a descriptor outside
the registry and its
[primitive family](appendix/glossary.md#primitive-family), and holds no
check. `IndexedDescriptorDemo` proves the `Sound` obligations of that
descriptor from its fields and local proofs, and instantiates them and
`descriptorWorld_pure` at it. The kernel regression
`IndexedDescriptorRegression` runs on the same descriptor the shape
derivations that each derived table reads (`Shape.infer`,
`Shape.Association`, `Shape.roles`, `Shape.argumentHint`, `Shape.arity` and
`Shape.allocates`), and the descriptor's validity contract, evaluators and
runtime calls. It instantiates `Shape.roles_sound`, the kernel lemma that
`roleTable_sound` applies at a binding's shape. It runs the steps of the
decoder and the resolver that take a primitive family on the family outside
the registry. The regression and the oracle module both import the
definitions, so the oracle imports no regression. Together they show that
these derivations and the `Sound` obligations need nothing beyond the
entry's fields. The derived tables and the theorems that the previous
paragraph names take a `PrimitiveBinding`, so these modules do not reach
them. A binding added to the registry reaches the derived tables through its
arm of `PrimitiveBinding.contract`. It reaches `primitive_total_and_typed`
and `primitive_runtime_erasure` through its named case in `registry_sound`,
which takes one case per binding. It reaches `primitive_frame` and
`primitive_fresh` through `PrimitiveBinding.allocates`, with no lemma of its
own, and `core_outcome` through `allocates_iff`.
[Add an indexed primitive](development/primitives.md) lists what such a
binding touches. `Sound` covers neither the lowering of an entry nor the
wire form of a family. `familyPrimitive_wireForm` proves the field list of a
decoded form for every family; the tests below cover the rest.

The following are Tested, not proved:

- The native program of every registry entry: the pinned LLVM modules of
  `tests/emit_golden.lean` and the modules that `scripts/check_indexed_native.sh`
  links and runs. `PrimitiveBinding.erasedCall_run` proves that the runtime
  operation of a call is the entry's erased evaluator.
- The wire form of every primitive, beyond the field list of a decoded form:
  `scripts/check_primitive_table.py`
  compares `primitives` of `cli/Frontend/Indexed.lean` with the families of
  `IndexedPrimitiveFamilies.lean`.
  `recorded_programs_keep_their_requests_and_diagnostics` in
  `tests/package_frontend.lean` compares the requests of programs that use
  every primitive with recorded ones. `public_decoder_rejects_unknown_fields_in_every_captured_record_shape`
  in `tests/protocol_shape.lean` adds an unknown field to one record of each
  record shape in its example packages, primitive records included.
- The resolution order of every family. `IndexedDescriptorRegression`
  checks that the `resolveFirst` of every family is duplicate-free and names
  only fields of the family. `MetricFormRegression` checks the order in
  which `flat` and `sharp` resolve and record their names, and the name that
  the resolver and the source checker report when two names do not resolve.
- The diagnostics of rejected primitive calls:
  `rejected_primitive_calls_keep_their_diagnostics` in
  `tests/rejected_diagnostics.lean` runs `check` on every package under
  `tests/emit_corpus/rejected/` and compares its exit code and output with
  the expectation under `tests/fixtures/rejected/`.

<a id="conditional-indexed-term-and-function-evaluation"></a>

### Indexed term, function and checked-program evaluation

**Current routes and their components.** The theorems of
`IndexedEvaluationSafety`, `IndexedFunctionSafety`, `IndexedArgumentSafety`
and `IndexedProgramSafety` are about every `CheckedModule` that the Core
audit returns. `ResourceSource` and `IndexedReverseCore` state
them for the Core modules of the current route. All of them speak of the
kernel's Core evaluator, which no entry point runs.

`IndexedEvaluation.Evaluates` is an equation about the actual
`Indexed.Core.Semantics.eval`: it provides a finite bound and the same value at
every larger observation fuel. It is not a second interpreter or an assumption
that evaluation succeeds. `IndexedEvaluationSafety.evaluation_total_and_typed`
proves this property by structural induction over every actual Core constructor,
including branches, argument sequencing, primitives, calls, pairs, let bindings,
packing, unpack bodies and scopes. Its premises are actual `HasType`, a valid
declaration environment, a typed value context, unique fresh allocation slots,
and an explicit `CallReturns` contract for every called function.

The conclusion includes result typing, world extension and an exact allocation
frame: slots outside the term's `allocatedSerials` remain unchanged. This frame
and the real numeric uniqueness audit preserve freshness during sequential
evaluation. Descriptor primitives expose their exact world update; branch
rebranding and package opening obey the same frame discipline. Field binding
uses the actual ordered `bindFields` operation and preserves the enclosing
context. Explicit globals are retained through the existing template-based
package transport.

`IndexedFunctionSafety.checked_function_returns_under_calls` consumes a member
of the actual `CheckedModule`. It derives a fresh activation by restricting the
world to parameter slots, evaluates the body, applies the declared result
compatibility and uses the checked return scope to discard local allocations.
It requires no freshness or injectivity premise on the ambient world.
`checked_call_free_function_returns` discharges the callee premise for functions
whose actual body has no calls.

`IndexedCallTransport` transports indexed values through actual reference
substitution. It uses the same runtime object on both sides, allowing a narrower
actual finite domain than the formal parameter domain. It does not assume equal
type metadata. Points and morphisms retain both endpoints; tokens retain all
object-index obligations. Valid existential package indices are fixed by call
substitution. `IndexedArgumentSafety.call_activation` uses the actual
`bindArguments`, checked parameter scopes, and `FinalArgumentsMatch` to construct
a typed callee environment and the required reference correspondence. The
declared return scope transports the result back to the caller; object results
receive the caller's fresh audited slot.

A loop of the Core carries a list of measures, which are linear forms of the
variables at its header. The type audit follows every path of the body to the
next iteration. It writes each number of the path as a linear form of the
values at the header and collects the linear inequalities that the conditions
and the integer operations give. It accepts the loop only if each path makes
the measures smaller in lexicographic order and the measure that shrinks was
not negative, or if the inequalities of the path contradict each other. An
inequality follows from the others only by a sum with natural weights that the
audit computes, so the search for the weights is not trusted.
`Termination.repeat_decreases` proves the decrease for the evaluator of the
Core, and `IndexedEvaluationSafety.safe_loop` proves by well-founded induction
that an audited loop has a typed, finite evaluation for every initial state.
The elaborator proposes the measures, and no theorem assumes that the proposal
is right.

`IndexedProgramSafety.checked_functions_total_and_typed` discharges every
`CallReturns` premise by induction over the actual `Dependency.OrderedFrom`
certificate obtained from `CheckedModule.ordered`. The real signature table and
runtime function lookup resolve to the same unique declaration. Every function
therefore has finite typed evaluation for every typed parameter environment,
without a callee-safety, evaluator-success or ambient-freshness assumption.
`checked_main_total` proves finite Int-valued evaluation of the accepted main.

`ResourceSource.pure_value_functions_total`, `pure_entry_functions_total` and
`pure_entry_main_total` apply those theorems to the executable Core of the
certificate of `ResourceSource.check`
([Code generation entries](#code-generation-entries)): the pure program's, and
the value library's of a resource entry. No route theorem states the totality
of the audit Core, which also includes unapplied/unused bodies; its typing
is stated by `pure_value_bodies_typed` and `IndexedAuthority.both_passes`.
Native generation receives
the compiled module of the pure program, the executable Core with its reverse
passes compiled into Core, checked again and validated.
`EmittedProgram.pure_entry_compiled` and
`IndexedReverseCore.public_resource_compiled` identify that module, and `compiled_functions_total` gives its functions
typed, finite evaluation. `compiled_main_total` states that the `main` of a
compiled module evaluates to an `Int` when its source Core was checked with a
required `main`.

These are theorems about the actual indexed Core evaluator, not equality with a
source interpreter or the retained legacy evaluator, native-code refinement,
storage safety, mathematical geometric axioms or numerical accuracy. Legacy
whole-source result correspondence and native refinement remain open; typed totality does not
complete the historical Stage 1 plan or establish Fast like C.

## Geometry standard-library migration regressions

**Current route and its components.** `GeometryCompatibility.wire_profile`
and `compiler_uses_checked_profile`, and `GeometryResults.wire_dimension_result`,
take the `CheckedInput` of `ResourceSource.Wire.check`: they are about the
public route. The other theorems of `GeometryCompatibility`
are about components. `checked_profile` takes the declaration certificate
`Source.CheckedDeclarations`. `prepared_profile` takes a successful
`prepareProgram` of the function compiler, and `lowered_profile` a
successful `Source.lower`. The route theorems apply them to fields of the
certificate: `checked_profile` to
`checked.pureProgram.authority.headers.declarations`, `lowered_profile`
to the field `lowered` of that declaration certificate, and
`prepared_profile` to `checked.pureProgram.prepareFrom`.

The ordinary `.vast` modules behind `std::geometry::scheme` and
`std::geometry::smooth` use the public source checker, whose entry point is
`ResourceSource.Wire.check`. The closure of the shipped library has no
`legacy_geometry`, because its module `scheme::affine` declares presented
affine forms; [Flat programs and the legacy geometry](protocol.md#flat-programs-and-the-legacy-geometry)
states the rule. The single `stdlib` entrypoint re-exports their canonical declarations and
arithmetic. Its explicit
`geometry_compat` export supplies old syntax through independently resolved and
validated declaration roles, without runtime forwarding or further editing rights.

`tests/stdlib_geometry.lean` holds the integration tests: native workflows,
whose programs exit with a fixed status or show the dimension that they check,
including unchanged original source, mixed annotations/pack/unpack,
dependent test objects, coherent source/profile renaming, re-export identity,
nominal separation, visibility, missing capabilities, Fn capture and unused-body
checking. Actual wire mutations change visibility, primitive/base roles,
capabilities, purported owner or compatibility metadata; both checking and
emission reject them. Direct
`GeometryCompatibilityRegression` cases check role contracts and additional
family constraints that would invalidate the legacy interface.

`VastitasOracle.GeometryCompatibility` imports the actual checker and proves:

- `checked_profile`: selected exports satisfy `GeometryProfile.valid` in the
  same independently accepted declaration environment.
- `settings_distinct`, `setting_contracts`, `origin_and_package`: the settings
  have distinct markers and exact checked origin/package roles using the same
  Point family and actual global base object.
- `prepared_profile`, `lowered_profile`, `compiler_uses_checked_profile`: the
  actual function compiler uses the exact profile certified by declaration
  checking, through their shared path resolver.
  `compiler_uses_checked_profile` states the equality of the two profiles
  for the pure program of an accepted request. `prepared_profile` and
  `lowered_profile` state the two resolver equations from which its proof
  derives it.
- `wire_profile`: the exact decoded request is accepted, its pure program is
  accepted by the authority checker, has that validated profile, and yields a
  typed executable Core. Existing all-body, authority, capture and codegen
  audits still apply.

These are structural checker guarantees. Whole-term indexed evaluation is supplied
by `IndexedProgramSafety`. General scheme/manifold mathematics, native equivalence and C
performance measurements are not established by these theorems or tests. See the
[library contract](https://github.com/MGYamada/Vastitas/blob/main/stdlib/src/geometry/README.md) and
[completion ledger](stage1-completion.md).

### Finite geometry result compatibility

**Component of the current route.** The theorems of `GeometryResults` are
about a validated geometry profile, read through the evaluators of its
primitive bindings. `wire_dimension_result` takes the `CheckedInput` of
`ResourceSource.Wire.check`, the public route. For the other roles
`GeometryCompatibility.checked_profile` supplies the premise of the role
theorems, the validity of the profile, from the declaration certificate.

`VastitasOracle.GeometryResults` connects the actual validated profile's seven
primitive roles to the retained finite `Runtime` operations after descriptor
erasure. `affine_result`, `base_result`, `origin_result`, `identity_result`,
`dimension_result`, `compose_result` and `apply_result` use the profile's actual
declaration lookup, including coherently renamed profiles. They do not require
singleton implementation domains or any specific library spelling.

`declared_primitive_erasure` composes that declaration lookup with the existing
`IndexedSemantics.primitive_runtime_erasure` theorem. It requires successful
logical primitive evaluation; typed total evaluation of accepted Core is supplied
independently by `IndexedProgramSafety`. `wire_dimension_result` instantiates the
role contract from the exact public checker. `GeometryCompatibility.checked_profile`
supplies the same premise for the other roles.

Erasure drops nominal/marker tags. These equations do not permit mixing bases,
equating distinct brands or fabricating endpoint evidence; the typing and world
theorems establish those obligations before erasure. This is operation-level
finite result compatibility, not whole-source equivalence or native compilation
correctness. [The migration map](internals/indexed-checker.md#finite-geometry-migration-acceptance) records how the separate
proofs and actual-source regressions fulfill the migration issues that
[History](#history) names without expanding their
claims to arbitrary geometry or the complete native toolchain.

<a id="tensor-packing-profile"></a>

The next paragraph is about the tensor packing profile, not about the
geometry library. **Current route and its components.**
`TensorNumerical.public_tensor_view_origin`, `public_tensor_packing_origin`
and `public_tensor_contraction_origin` take the `CheckedInput` of the
public route. Each states that the declaration environment of a receipt of the
accepted entry is the numerical environment of the accepted pure program,
and the first also that the receipt's values bind its view under its name.
The other theorems of `TensorNumerical` are about the tensor checker that
this route uses.

The finite [rank-three tensor/packing profile](linalg/networks-and-packing.md#packing-and-contraction) adds actual
ordered-axis and corresponding-dual certificates. `VastitasOracle.TensorNumerical`
connects accepted physical groupings, coordinate bounds and initialized packing
outputs to exact emitted transitions and public declaration origins. The finite
coordinate-reference equality retains summation order without field axioms.
Native/C/FFI refinement, floating laws, general tensor-category laws and C parity
are separate obligations; the tensor source and native tests do not prove them.

### Generative owned-map packages

**Current route and its components.** `public_operation_origin`,
`public_result_origin` and `TensorTree.public_tree_origin` take the
`CheckedInput` of the public route. `StorageCachedPacking.public_capture_origin`
and `public_consumer_origin` take the certificate `Checked` of
`ResourceSource.check` for a required entry point. Each of the five
states that the declaration environment of a receipt of the accepted entry
is the numerical environment of the accepted pure program. The
other theorems of this subsection are about the resource checker that this
route uses.

`VastitasOracle.StorageOwnedPackages` imports the actual resource/source checker.
`actual_transition`, `preserves_storage`, `opening_fresh`, `opening_witnesses`,
`closed_target`, `opening_target_profile` and `actual_result` expose accepted pack/open/move and dependent
return contracts; `result_initialized_bytes` derives actual byte initialization.
`move_has_no_native_instruction` states exact erasure by the
existing native lowerer. `public_operation_origin` and `public_result_origin`
connect receipts to the declaration environment of the same checker result. Both branch receipts and independent unused-body probes are retained.
See [the bounded package contract](linalg/maps-and-gemm.md#owned-map-packages) for rejection/native
coverage and remaining general-package, dynamic-shape and refinement boundaries.

The [bounded contraction-tree profile](linalg/networks-and-packing.md#contraction-trees) adds
`TensorContraction` and `TensorTree` oracle modules over actual checker receipts.
They prove generic grouping bounds/injectivity, rank-two neutral physical
embedding, selected-axis finite coordinate references, reconstructed connected
producer coverage, ordered nominal boundaries, exact resource replay and public
origins. Native permutation tests and matched C evidence remain separate from
C/FFI/BLAS refinement and floating or categorical laws.

`VastitasOracle.StorageDependencies` imports the actual dependency table and
resource runner. An accepted raw prefix ending with a live dependency decomposes
into an actual earlier capture and an accepted action suffix preserving that
entry throughout. Freshness and used-name monotonicity exclude recapture after
invalidation or forgetting; writes and joins invalidate the dependency. The
actual checked-cache/consumer and receipt corollaries require an explicit accepted
intervening replay. The right-arm theorem includes the accepted left run and
exact allocator reseed; it does not treat branch-local receipt code as a root
prefix. Automatic extraction from arbitrary nested source receipts remains a
separate source-correspondence obligation.

`VastitasOracle.StorageCachedPacking` extracts accepted pack/capture transitions,
current source/scratch versions, exact nominal packed operands, emitted
capture/require/GEMM schedules, public environment origins and metadata erasure.
Closed plans require all dependency handles forgotten. These are logical
resource/history and actual-checker facts; they do not prove copied heap contents,
BLAS arithmetic, whole-source/native refinement or AD residual correctness.
See [the bounded packing cache](linalg/networks-and-packing.md#caches).

## Explicit diagonal metric certificates and ideal laws

**Component of the current route.** The theorems of `StorageMetric` are
about the metric certificates and the entry execution of the resource
checker that the public route uses. `StorageMetricLaws` states
laws of ideal finite coordinates.

[Diagonal metrics](linalg/transforms-and-metrics.md#adjoints-for-diagonal-metrics) use the actual `StorageMetric` acceptance
certificates. `VastitasOracle.StorageMetric` links declared form/basis identity,
exact bounded-Int realization, live original inputs, initialized output and
precise emitted actions. Pairing includes acceptance of its full eight-action
scratch-write/release/read/GEMM/release expansion and restores caller loans and
allocation owners. Public receipt origins refer to the same accepted declaration
environment; arbitrary supplied coefficient tables are not metric witnesses.
The existing dependency-history proofs cover these writes, including the
compound scratch/output invalidation and fresh temporary-name ledger.

`StorageMetricLaws` imports these definitions and Lean core's `Grind.Field`,
with an explicit additive/multiplicative involution. `IsCharP K 0` embeds the
actual metric's nonzero Int entries without introducing a fresh nondegeneracy
assumption. The finite-coordinate laws include linearity, semilinearity,
Hermitian symmetry, the defining adjoint pairing equation, and contravariance
under equality of the entire intermediate form. Actual-certificate corollaries
specialize exactly those selected metric fields. They do not assert that an
unrelated buffer contains a matrix product or that NativeFast arithmetic refines
the ideal formulas. No mathlib, custom axiom, numerical error bound, or native
refinement claim is added. Native bit/cost and failure-preservation tests are
separate evidence.

## Exact affine algebra checker

**Component of the current route.** The oracle theorems of this section are
about the exact algebra runtime, the declaration audit `validAffine` and the
bindings of the `relative` family. Presented affine declarations reach them
through the wire protocol, whose entry point is `ResourceSource.Wire.check`.
The certificate of an accepted request holds its declaration certificate as
`checked.pureProgram.authority.headers.declarations`.
`IndexedSource.checked_declarations` states that the declaration environment
of that certificate is valid. In a valid environment each `affine` entry
satisfies `validAffine`, the hypothesis of `validAffine_sound`. No theorem
states this chain for a request as one statement.
The theorems of the last subsection are Proved (bridge) and read these
kernel and oracle definitions.

Stage 2's finite affine-geometry profile rests on an exact QQ polynomial core. [Presented affine declarations](affine-geometry.md) states its source syntax. A request of the wire protocol carries the declarations, and `tests/affine_geometry.lean` exercises that public path.

- **Runtime arithmetic.** `lean-kernel/VastitasKernel/AlgebraRuntime.lean` imports only Init, and `scripts/check_boundaries.py` enforces this as a runtime boundary. It keeps sparse polynomials canonical: exact core `Rat` coefficients, nonzero terms, and strictly decreasing monomials in degLex order (total degree first, then lexicographic with coordinate 0 most significant). Division takes fuel from an order embedding of the dividend's leading monomial, so evaluation is total and the exact invariant `dividend = Σ qᵢgᵢ + remainder + rest` holds at every step. Maps between presented objects carry their source ring's basis, so composition, pairing, equality and coefficient reads need no environment.
- **Bases.** In `AlgebraBasis.lean`, `computeTracked` runs Buchberger's algorithm with cofactor tracking. It is untrusted. `verify` independently checks a stored certificate:
  - the basis is canonical, monic, strictly ordered and reduced;
  - each basis element is its cofactor combination of the relations;
  - each relation and each S-pair divides to remainder zero, with the quotient identity, and for S-pairs the standard-representation bound, checked exactly.

  Both phases share the `algebraWork` budget, and every produced polynomial is bounded by `algebraTerms`. A violation is `E_LIMIT`; a failed identity is `E_AFFINE_RELATION`. The linear combinations of `verify` (`combine`) use the budgeted product and sum for every product and partial sum, so an intermediate product beyond `algebraTerms` is `E_LIMIT` even when it cancels in the final sum, and `VastitasOracle.AlgebraBasis.combine_ok` proves that a successful run returns exactly `combination`.
- **Budgeted substitution.** `power`, `substitute`, `reduce` and `compose` are the budgeted forms of `Poly.pow`, `Poly.subst`, `normalForm` and `Map.compose`. Every check-time substitution uses them, in the checker and the audit alike: structure maps, pullback relations and triangles, base chains, base isomorphisms and evidence composites. `VastitasOracle.AlgebraBasis.substitute_ok`, `reduce_ok` and `compose_ok` prove that a successful budgeted run returns exactly the unbudgeted result, so the budget adds only the possibility of `E_LIMIT`. Runtime composition in compiled programs is unbudgeted. Elaboration runs exactly the audit's budgeted actions, with the same partition: `checkMorphism` (normal forms, relations and triangle) for morphisms; `checkIso` and `fiberImages` together for fiber products; and `checkComposite` for evidence. A declaration that elaboration accepts therefore never exceeds the audit's budget, and an over-budget check is reported as `E_LIMIT` at its declaration. `AffineFiberRegression` and `AffineOpenRegression` exercise the base-isomorphism, evidence and restrict budgets directly.
- **Proved.** `VastitasOracle.AlgebraBasis.verify_sound` and `certify_sound` show that a successful verification establishes every recorded identity (`CertificateValid`). These are identities between kernel `Poly` operations. The correspondence of those operations with `MvPolynomial (Fin n) ℚ`, and the canonical normal forms given by Buchberger's criterion, belong to the mathlib bridge and are not claimed here.
- **Tested.** `VastitasAlgebraTest.BasisRegression`, run by `scripts/check_kernel_regressions.sh`, compares the kernel's bases and normal forms with the independent Python model `scripts/affine_algebra_reference.py`, using the shared fixture `tests/fixtures/algebra-bases.json`. It also checks:
  - that ε survives, and ε² vanishes, in QQ[e]/(e²);
  - the written order of pullback composition;
  - forged, unordered, non-reduced and incomplete certificates;
  - the 16/17-generator and 32/33-relation boundaries;
  - the term and work budgets.

  `python3 scripts/affine_algebra_reference.py --check` keeps the fixture current, and `scripts/test_affine_algebra_reference.py` checks the Python model's own Buchberger, reducedness and divisor-order invariants.

### Presented affine declarations

The kernel's source AST has `affine` declarations. A declaration
`spec[g₁, …] relations(…) over B by(b ↦ p, …)` names one canonical presented
QQ-algebra.

Representations and constraints:

- **Implementation.** The implementation uses the representation
  `presentedAffine rational`, which has no descriptor capabilities and cannot
  back a plain `global`.
- **Bounds before expansion.** Polynomial syntax is checked before it is
  expanded: degree and exponents ≤ 16, literals ≤ 64 digits, then the term and
  work budgets.
- **Elaboration.** It computes reduced bases and ordered structure images in
  base-chain order. Declaration order does not matter.
- **Chains.** Missing, cyclic or non-presented bases are `E_AFFINE_BASE`, and
  chains longer than 16 are `E_LIMIT`.
- **The `structural(i, j)` constraint.** It holds only for canonical global
  objects with `j` on the declared base chain of `i`. It compares identities,
  never markers or shapes, and local brands never satisfy it.

The declaration audit re-verifies all stored data (`validAffine`).
`AffineDeclarationRegression` covers:

- acceptance and order independence;
- chains and constraint positives and negatives;
- source rejections;
- descriptor and sealed-family non-regression;
- tampered-Core cases.

`VastitasOracle.AffineDeclarations` proves:

- `validAffine_sound`: an accepted entry has a presented implementation, a
  bounded duplicate-free chain, a valid certificate, and a structure map
  whose bindings cover the base and whose base relations pull back into the
  ideal;
- `chainOf_spec` and `structural_holds`;
- `presented_not_descriptor` and `sealed_families_exclude_presented`: the
  two-index `Point`/`Morphism`/`sameBase` contracts are unchanged and never
  range over presented objects.

A request carries these declarations as records of kind
`affine`. [The wire protocol](protocol.md#algebraic-affine-forms)
states their fields.

### Morphisms over a base

The sealed three-index `relative` family carries exact pullback maps between
presented objects. It has six closed bindings: `relativeConstant`,
`relativeCompose`, `relativeView`, `relativeEqual`, `relativeCoefficient` and
`relativeIntPoint`, with `Bool`, `Int` and `Pair<Int>` operand and result types.
`VastitasOracle.AffineMorphisms.relativeConstant_sound` proves that an accepted
morphism has its source's arity and basis, normal-form images of exactly the
target's coordinates, exact quotient identities for every target basis element
and the commuting triangle with both stored structure maps.

The following theorems hold for each of these bindings:

- the per-binding totality theorems (`relativeConstant_total` …
  `relativeIntPoint_total`) in `VastitasOracle.IndexedSemantics`;
- the extended `primitive_total_and_typed` and `primitive_runtime_erasure`;
- typed value transport through package fields, renaming and world agreement.

`compose_images` states the written pullback order, and `view_requires_chain`
the chain condition for base views. The following regressions and tests cover
this profile:

- `AffineMorphismRegression`: elaboration and specific rejections (relation,
  variance, coordinates, triangle, identity, structure, coefficients, views,
  family contracts) and tampered-map rejections;
- `tests/affine_geometry.lean`: native execution of the acceptance observations,
  a mutation that changes the native result, endpoint errors, and forged wire.

Native execution is tested, not proved.

### Fiber products and Cartesian evidence

`fiber(L, R)` stores a `Construction.fiber` whose presentation the audit
re-derives from the factors' stored data on every check (`checkConstruction`).
The presentation consists of:

- the qualified coordinates;
- both bases, embedded;
- the equation of the two structure maps;
- the left structure map.

A product over separately declared bases needs a `via` isomorphism, which is
checked to respect relations and to compose to the identity both ways
(`checkIso`).

Evidence bindings are never callable:

- `relativeIso` records two valid declared morphisms that are mutually
  inverse.
- `relativeCartesian` records two arrows that target the fiber's factors over
  its base, and a declared inverse of `pair(first, second)` on both sides.

Each reference carries a canonical declaration ID, its application and the
exact map. `IndexedSource.checked_morphism_reference` connects each reference
in accepted evidence to that primitive in the returned Core. Even another
pair of mutually inverse maps fails the check if the maps differ from those
declared under the referenced IDs.

During one pass, a descriptor reuses a morphism check only for the same ID,
application and map. `Core.auditPrimitives_eq` proves that this gives the
same result as checking each binding separately. `Core.validDeclarations_eq_once`
also accounts for lookup of the referenced declarations and the checks of
metric evidence. Source elaboration and Core auditing use separate tables.

The same pass shares composites to a base across morphisms, principal
opens and glued objects. A stored result belongs to one declaration
environment and one pair of object and base IDs. It records the chain
length and the work already spent. Extending a chain starts at that work
count. `StructureImages.read_eq` proves equality with the original budgeted
computation, including errors. The compiler discards the table at the end
of the pass. `AffineData` and the mathematical interpretation of its maps
are unchanged.

`relativePair` is total and typed, and erases to `Map.pair`.

The following oracle theorems hold:

- `VastitasOracle.AffineFibers.checkConstruction_fiber`: accepted fiber data
  is the derived presentation. For a `via` fiber, it also exposes the
  declared base of the right factor and the checked isomorphism.
- `AffineFibers.checkIso_sound`: an accepted base isomorphism gives one
  canonical image for each coordinate on both sides. The forward and inverse
  images each respect the relations. The two maps compose to the identity
  both ways (`IsoValid`).
- `AffineFibers.cartesian_sound`: the exact identities above.
- `relativePair_total`, together with the extended erasure theorem.

`AffineFiberRegression` covers:

- the fiber of `x² = t` over 0, with basis `[x², t]`;
- the projections;
- a `via` product;
- `pair`;
- rejections;
- tampered-Core cases.

`tests/affine_geometry.lean` executes `pair` and the projections natively, and
rejects forged fiber and evidence wire. That the presented fiber is the
categorical pullback, `IsPullback` for `Spec`, is a mathematical statement for
the bridge.

### Principal opens and restriction

`localize(X, f)` stores a `Construction.localization`. The audit re-derives
its presentation from `X`: `X`'s coordinates and the inverse coordinate, `X`'s
basis and `u·f − 1`, over `X` by the inclusion.

`restrict(φ)` elaborates the induced map `D(φ^#(f)) → D(f)`. The kernel checks
that the source open is the preimage, and the generic morphism audit then
checks relations and both structure maps.

`VastitasOracle.AffineFibers.checkConstruction_localization` proves that an
accepted open is the derived presentation.

`AffineOpenRegression` covers:

- `D(t)`;
- `restrict` along `t ↦ t²`;
- the open inclusion;
- the transition `D(x) ≅ D(y)`;
- `D(0)` as the zero ring;
- rejections and tampered opens.

The example executes `restrict` natively. That `D(f)` is the basic open
`Scheme.basicOpen`, with `IsLocalization.Away` and preimages, is a
mathematical statement for the bridge.

### Stage 2 bridge: Buchberger's criterion

The theorems of this subsection are Proved (bridge). No public checker route
calls them. Those of `Kernel` read the kernel and oracle definitions of the
subsections above.

`lean-bridge/VastitasBridge/AlgebraicGeometry/Buchberger.lean` proves, in plain Mathlib over any field and any `MonomialOrder`, what a verified certificate means. The pinned Mathlib supplies division (`MonomialOrder.div`), `sPolynomial` and `sPolynomial_decomposition'`, but no Gröbner-basis theory. All names below are in `VastitasBridge.AlgebraicGeometry.Buchberger`, are required by `lean-bridge/Audit.lean`, and are replayed by `leanchecker`.

- **Criterion (proved in general).** `isGroebnerBasis_of_sPairReduces`: suppose every S-polynomial of a finite family `g` is an exact combination `Σ qₗ gₗ` with `deg(qₗ gₗ) ≤ deg S` whenever `S ≠ 0` (`SPairReduces`). Then `g` is a Gröbner basis of the ideal it spans: some leading monomial of `g` divides the leading monomial of each nonzero ideal element (`IsGroebnerBasis`). The core lemma is `exists_isStandardRep`, and `IsGroebnerBasis.span_leadingTerm` identifies the leading-term ideal. No fallback to special bases was needed.
- **Canonical normal forms (proved).** Modulo a Gröbner basis of `I`, let `r` be fully reduced with `f - r ∈ I` (`IsNormalForm`). Then `r` is unique (`normalForm_unique`), `f - f' ∈ I` iff the two remainders agree (`sub_mem_iff_normalForm_eq`), and `f ∈ I` iff `r = 0` (`mem_iff_normalForm_eq_zero`). `exists_isNormalForm` takes `r` from Mathlib's division.
- **Relations (proved).** `span_eq_of_cofactors` gives ideal equality from relations that reduce to zero and from cofactor rows. `list_isGroebnerBasis_of_certificate` states the kernel certificate's shape over lists, with S-pairs only for `i < j`. `sPairReduces_of_normalized` accepts the kernel's S-polynomial, which is Mathlib's divided by both leading coefficients.
- **Orientation.** `degLex_lt_iff_exists` and `degLex_X_lt_X`: Mathlib's `degLex` on `Fin n` also makes coordinate 0 most significant, so kernel coordinate `i` is `X i` with no reversal.
- **Kernel correspondence (proved).** `VastitasBridge.AlgebraicGeometry.Kernel` reads the actual kernel and Oracle definitions.
  - `canonicalEquiv`: canonical kernel polynomials of arity `n` correspond to `MvPolynomial (Fin n) ℚ`.
  - The kernel order is `degLex` (`compare_lt_iff`), and kernel arithmetic is polynomial arithmetic (`toMv_add`, `toMv_mul`).
  - The kernel S-polynomial is `normalizedSPolynomial` (`toMv_sPolynomial`).
  - `divide_spec` and `normalForm_spec`: kernel division keeps `p = Σ qᵢ gᵢ + r` and its fuel always suffices (`encode_lt`). `normalForm` is canonical and fully reduced.
  - From `(verify c).run s = .ok ((), s')`, `verify_isGroebnerBasis` proves that the stored basis is a Gröbner basis of the relation ideal.
  - `verify_normalForm_eq_iff`: two canonical polynomials have equal kernel normal forms iff they are congruent modulo the relations. `verify_mem_iff`: a polynomial lies in that ideal iff its normal form is `[]`.
  - Cofactors and relation quotients may be any stored term lists. The S-pair representations are rederived from the kernel's own division, because `standard` reads only the first term of each quotient.
- **Affine objects and morphisms (proved).** These results are about kernel data that `verify`, `checkAffine` and `checkConstruction` accepted.
  - *Presentations.* `toMv_subst`: kernel substitution is `aeval`. `Presented c` is `ℚ[x]/(relations)`. Classes are equal exactly when the kernel normal forms are (`Verified.normalForm_eq_iff`), and every accepted declaration is verified (`verified_of_validAffine`).
  - *Morphisms.*
    - `pullbackHom` gives an accepted map's `AlgHom`.
    - `pullbackHom_compose` and `specMap_compose`: composition is reverse composition of ring maps, and the scheme morphisms compose in the written order.
    - `pullbackHom_subst`: substitution without reduction gives the same composite ring map.
    - `images_eq_iff`: the kernel's `same` decides equality of the ring maps.
    - `MorphismValid.bridge` and `pullbackHom_triangle` cover accepted morphisms and their triangle with the structure maps.
  - *Dual numbers.* For `D = ℚ[e]/(e²)` (`relationIdeal_dual`), ε ≠ 0 and ε² = 0. The points `p : t ↦ ε` and `q : t ↦ 0` differ (`p_ne_q`). They agree after the closed point (`closedPoint_comp`), and their `Spec` maps have the same underlying continuous map (`spec_base_eq`).
  - *Principal opens.*
    - `equivAway`: the presentation `ℚ[x, u]/(I, u·f − 1)` is `Localization.Away f`.
    - `range_comap_toL`: its `Spec` has image `D(f)`.
    - `specMap_preimage_basicOpen` (`Scheme.preimage_basicOpen`): basic opens pull back to basic opens.
  - *Fiber products.*
    - `Fiber.isPushout`: the fiber presentation is a pushout of rings.
    - `Fiber.isPullback`: its `Spec` is a pullback of schemes (`isPullback_SpecMap_of_isPushout`, the result behind `pullbackSpecIso`).
    - `isoTensor`: it is `A ⊗[R] B`.
    - `specMap_pair`: `pair` is `pullback.lift`.
  - *Base isomorphisms.*
    - `pullbackHom_inverse`: two kernel maps whose composites are the kernel's identity both ways are inverse ring maps. `pullbackHom_identity` identifies the kernel's identity images with the identity map.
    - `equivOfImages`: such maps give an `AlgEquiv` of the presented algebras.
    - `isoValid_bridge`: the facts of an accepted `checkIso` (`IsoValid`) give such a pair of maps.
  - `certificate_of_checkConstruction`, for fibers and for principal opens: accepted constructions have exactly these presentations.
- **Hypotheses discharged.** The fiber and principal-open theorems are stated for given structure maps (`Images`, `Respects`).
  - For accepted declarations, `validAffine_structure` supplies both. Canonicity combines the Oracle's `validAffine_images_normal` (each stored image is the normal form of its binding), `validAffine_bindings_canonical` (the kernel's structure check makes bindings canonical) and `normalForm_spec`. `structureValid_bridge` gives the relation part.
  - In a valid environment, `Fiber.accepted` and `PrincipalOpen.accepted` derive every hypothesis of `Fiber.isPullback`, `equivAway` and `range_comap_toL` from acceptance. That includes the canonical localized element, from `checkConstruction_localization_element`.
  - This includes a fiber declared `via` a base isomorphism. The Oracle's `checkIso_sound` records `checkIso`'s facts. `checkConstruction_fiber` exposes them for `via` fibers. `isoValid_bridge` makes the chosen maps inverse ring maps. The composed right structure map is the right factor's structure map followed by the isomorphism (`pullbackHom_subst`). `Images.subst` and `Respects.subst` derive its `Images` and `Respects` from acceptance.

<a id="smooth-affine-geometry-and-reverse-pullbacks"></a>

## Smooth affine geometry and reverse pullbacks

**Current route and its components.** The theorems whose names begin with
`public_` are about the current route: they take the `CheckedInput` of the
entry point or the result of `LLVM.Emission.check`. The other theorems of this section are about the
smooth runtime, the declaration audit, the primitive registry and the
compilation of reverse sites, which the routes use. The bridge theorems
read these kernel and oracle definitions.

[Smooth affine declarations](language/smooth-declarations.md) run on
`lean-kernel/VastitasKernel/SmoothRuntime.lean`, which the checker and
generated programs share, and on the certificate checks of
`SmoothDeclarations.lean`. The runtime imports only `AlgebraRuntime`. The
[acceptance map](stage3-acceptance.md) links each acceptance condition to the
evidence below. **Proved (oracle)** means a mathlib-free theorem in
`lean/VastitasOracle/`; `scripts/audit_axioms.lean` audits every such module
and admits only `propext`, `Classical.choice` and `Quot.sound`. **Proved
(bridge)** means a mathlib theorem in `lean-bridge/`, which `lean-bridge/Audit.lean`
requires by name. **Tested** means a regression or native test.

<a id="compiled-reverse-core"></a>

### Compiled reverse Core

After acceptance, the kernel compiles each reverse pass of the executable
Core that it can read into Core of its own (`lean-kernel/VastitasKernel/IndexedReverse.lean`).
Code generation receives the result, `compiled`, on every public path. The
[compiled reverse Core acceptance map](reverse-core-acceptance.md) links each
claim below to its tests and theorems.

- A [reverse site](appendix/glossary.md#reverse-site) is a call whose
  [derivative rule](appendix/glossary.md#derivative-rule) is a reverse pass:
  a cotangent pullback in either mode, a differential, or `cotangent_backward`
  on a tape that `linearize` builds. The tape may be bound by a `let` whose
  map and point are variables, literals or calls of non-allocating
  primitives; any other tape, such as one over a call result or a branch
  value, keeps the runtime reverse pass.
- The compilation reads the maps of a site through the derivative rules. A
  call whose rule is `chain` composes the maps of two operands, and a `let`
  whose definition may be copied to the site is read through. A nullary call
  of a declared map is a step along its
  [Jacobian table](appendix/glossary.md#jacobian-table). Every other map value
  is an [opaque step](appendix/glossary.md#opaque-step). The compilation reads
  at most `reverseLeaves` maps of one site. A `let`-bound map whose recorded
  maps exceed the remaining budget is one opaque step; a map operand whose own
  `compose` calls exceed it is one opaque step as a whole. The reading goes
  through at most as many levels as there are `let`s in scope, plus 64, and
  the record of a `let` never admits a deeper reading than its own, so no
  reading is undone.
- The [forward Core](appendix/glossary.md#forward-core) binds the input
  point r₀ and its images rᵢ = mᵢ(rᵢ₋₁) as ordinary Core values. The images
  are evaluated points; r₀ is the point operand as the source gives it, so a
  composite point is evaluated again by each step that reads it. It stands at
  a saved site, and inside the generated function of a recomputing site. r_k
  is the primal value, and r₀, …, r_{k−1} are the
  [residuals](appendix/glossary.md#residual). A differential also binds its
  seed, the unit covector at r_k: the coordinate covector of its
  1-dimensional target.
- The [backward Core](appendix/glossary.md#backward-core) is a generated
  function. It pulls the seed back along m_k, …, m₁: a declared map by its
  Jacobian table, an opaque step by the
  [runtime reverse pass](appendix/glossary.md#runtime-reverse-pass) in the
  site's residual policy. The function takes the map value of each opaque step
  as a parameter. A saved site passes every point: the residuals and the
  primal value. A recomputing site passes r₀, and the function evaluates again
  the images that its steps read; the image of a last opaque step is not
  read, so it is not bound.
- The kernel declares the step bindings of each site and its generated
  function in the scope of the function that holds the site, under reserved
  names (`__vastitas_rd…`, `__vastitas_rf…`). No source and no wire request
  can name them.
- `Core.Typing.checkModule` checks the generated module again, as it checks
  source-derived Core. A failed audit is an internal error
  (`E_INTERNAL_REVERSE`). `validate` states that the generated module and its
  ledger are what `generate` returns for the source module. `compile` builds
  them that way, so the statement holds by construction: it is the
  certificate `Compiled.validated` from which the oracle reads the compiled
  module, not a check, and `compile` fails only when the Core audit does
  (`compile_fails_only_by_audit`). It cannot detect an error of the
  generator. The oracle theorems below, stated on the kernel's own templates
  and on every entry of a compiled module, are what rule such errors out. A
  module without a reverse site compiles to itself.
- The compilation rejects no accepted program. A site stays a call of the
  runtime reverse pass when its maps cannot be read, or when a family of the
  generated Core does not cover one of its objects. It also stays when its
  declarations would exceed the 4096 declaration ids of a module. A function
  whose compiled Core would exceed `generatedLets` keeps all its sites.
- The compilation runs once, on source Core. An opaque step calls a
  `cotangent_pullback` declaration, so compiling generated Core again would
  compile that step again.

### Stack-safe runtime code

The oracle and bridge theorems below are about the definitions of
`SmoothRuntime.lean` and `AlgebraRuntime.lean` by structural recursion. Some
of these definitions recurse once per `compose` node of a program, per unit of
an exponent or per term of a polynomial. A short program builds a chain of
2¹⁸ nodes, a composite with an exponent of 2¹⁸ or a composite of more than
10⁵ terms, so code compiled from them would need native stack in proportion.
A generated program evaluates `main` on the stack of its initial thread,
which is about 8 MiB by default on Linux and macOS. Each of these definitions
has a replacement whose recursive calls are tail calls, which Lean compiles
to a loop. A kernel theorem with Lean's `csimp` attribute states that the
definition equals its replacement, for every input. Lean then compiles every
use of the definition to the replacement, in the kernel and in generated
programs. No oracle or bridge statement changes. Each theorem in the table
is a kernel theorem: it stands next to its definition in `lean-kernel/`, and
`scripts/audit_axioms.lean` audits it with the rest of the kernel.

| Definition | Replacement | Kernel theorem | Cost against the definition |
| --- | --- | --- | --- |
| `Program.eval` | `evalSafe`: a list of the programs that wait for their input | `Program.eval_eq_evalSafe` | The same maps at the same points |
| `Program.denote` | `denoteSafe`: a list of tasks and a stack of maps | `Program.denote_eq_denoteSafe` | The same composites. It composes the two sides of every node, so it keeps the association of the tree: `SmoothRuntime.compose` is not known to be associative on maps that are not canonical |
| `Program.reverse` | `reverseSafe`: a list of the programs that wait for their seed, each with its input point | `Program.reverse_eq_reverseSafe` | The same forward evaluations: one of `before` at every node. It is the recomputing pass, not a taped one. Its time is quadratic in the length of a chain that is deep in `before`, and linear in one that is deep in `after`. The definition keeps the same input points in its stack frames |
| `Program.record` | `recordSafe`: the steps last to first, reversed once | `Program.record_eq_recordSafe` | Linear in the number of nodes. The definition appends at every node, which is quadratic on a chain that is deep in `before` |
| `npow` | `npowSafe`: binary exponentiation | `npow_eq_npowSafe` | One squaring per binary digit of the exponent and one product per digit that is one, where the definition multiplies once per unit |
| `evalAt` | `evalAtSafe`: a running sum | `evalAt_eq_evalAtSafe` | The same products, added from the leading term on |
| `partialDerivative` | `partialDerivativeSafe`: `List.filterMap` | `partialDerivative_eq_partialDerivativeSafe` | The same terms |
| `Poly.add` | `Poly.addSafe`: the merged terms last to first, reversed once | `Poly.add_eq_addSafe` | The same comparisons, and one more pass over the merged terms |
| `Poly.pow` | `Poly.powSafe`: a running product | `Poly.pow_eq_powSafe` | The same multiplications in the same order, up to the first product that is zero. `Poly.mul` is not known to be associative on polynomials that are not canonical, so the replacement does not square |

The other recursions stay as defined. `dot` and `monomialValue` recurse once
per coordinate, and an object has at most 16 coordinates.
`Program.inputArity` and `outputArity` are tail calls. `Program.wellTyped`
appears only in propositions. No generated program calls the derived `Repr`
and `DecidableEq` instances of `Program`, and the checker holds no program
deeper than a declared map. The list functions that the runtime calls are
tail recursive in Lean's library or have `csimp` replacements there.
`Poly.add` and `Poly.pow` also serve the presented affine runtime, where
`relative_compose` substitutes at run time.

### Oracle theorems

All of these are Proved (oracle). Names are relative to `VastitasOracle`.

| Module | Theorems | Statement |
| --- | --- | --- |
| `SmoothDeclarations` | `smoothAffine_sound`, `smooth_objects_are_declared`, `sealed_families_exclude_smooth`, `smooth_families_exclude_foreign`, `smoothCompose_reifies`, `core_compose_reifies` | An accepted smooth object has a smooth implementation and distinct coordinates within the generator limit; in a valid environment there is no smooth global; the Stage 1 point and morphism families and the Stage 2 relative family never range over smooth objects; `compose` evaluates to the program node `Program.compose`, in Core and at run time |
| `SmoothPrimitives` | `smoothConstant_total`, `smoothCompose_total`, `smoothEqual_total`, `smoothComposite_total`, `smoothIntPoint_total`, `smoothPoint_erasure`, `smoothConstant_sound`, `smoothCompose_sound`, `smoothEqual_sound`, `smoothIntPoint_sound`, `smoothComposite_sound` | Each smooth map primitive returns a value of its checked type and erases to the runtime; its `Sound` instance combines both |
| `SmoothCanonical` | `add_canonical`, `mul_canonical`, `subst_canonical`, `compose_wellFormed`, `composite_wellTyped` | Canonical sparse polynomials are closed under the runtime operations, so the composite of a well-typed program is well typed |
| `SmoothFibers` | `fiberVector_total`, `fiberAt_total`, `fiberEqual_total`, `fiberComponent_total`, `fiberPairing_total`, `cotangentPullback_total`, `differential_total`, `linearize_total`, `cotangentBackward_total`, `fiberVector_erasure`, `fiberVector_sound`, `fiberAt_sound`, `fiberEqual_sound`, `fiberComponent_sound`, `fiberPairing_sound`, `cotangentPullback_sound`, `differential_sound`, `linearize_sound`, `cotangentBackward_sound` | Each fiber and tape primitive returns a value of its checked type and has its `Sound` instance; a tape satisfies its residual relation |
| `SmoothRuntime` | `pullback_spec`, `pullback_saved_eq_recomputed`, `backward_forward`, `forward_residual`, `backward_linearize`, `backward_foreign_seed`, `pullback_wrong_point`, `pullback_none`, `pullback_mem_of_wellTyped`, `pullback_stepwise`, `pullback_identity`, `fiberEqual_none_left`, `component_ne_failure` | Structural facts that unfold the implementation: the two modes and the tape agree, a seed over another point gives the failure value, the failure value is absorbing and observably distinct, a result lies over the input point, a composite pulls back stepwise, the identity pulls back to itself |
| `SmoothCalculus` | `evalIn_subst`, `dual_tangent`, `evalAt_partial_subst`, `cot_compose`, `eval_denote`, `backward_eq_cot`, `backward_eq_cot_saved`, `pullback_composite`, `pullback_eq_composite`, `reverse_add`, `reverse_scale`, `pullback_add`, `pullback_scale`, `pullback_linear`, `Cov.pullback_comp`, `Cov.pullback_id`, `Cov.pullback_runtime`, `Regression.shear_correct_order`, `Regression.shear_reversed_order` | The chain rule without mathlib: evaluation in any commutative ring that receives `ℚ`, the directional derivative in the dual numbers, and the reverse pass of a well-typed program as the cotangent pullback `cot` along its denoted map, in both modes; the linearity of the pullback in the seed, in both modes; the typed covector fragment ported from the polynomial cotangent proof, with the noncommuting shears |
| `SmoothReverse` | `core_cotangent_pullback`, `core_differential`, `core_linearize`, `core_cotangent_backward`, `core_backward_linearize`, `core_pullback_compose`, `smooth_differential_metric_free` | An accepted Core node of each reverse-pass binding evaluates to the runtime operation on its operand values, with its checked type; a pullback along a Core `compose` node runs on the program node; `differential` and `cotangent_pullback` take no environment |
| `SmoothJacobian` | `coordinates_ratPoint`, `coordinates_applyPoint`, `transposeApply_jacobian`, `jacobianStep_eq_of_output`, `jacobianStep_eq`, `pullback_congr_point`, `pullback_stepwise_applyPoint`, `smoothApply_sound`, `cotangentJacobian_sound`, `registry_reverse_sound` | The steps of compiled reverse Core: an evaluated point has the coordinates it was built from; a step by a Jacobian table is the pullback along its declared map when the saved output is the image of the input, in either mode; the two step bindings have their `Sound` instances; every registry entry keeps the promise of its derivative rule (`ReverseSound`) |
| `SmoothReverseCore` | `forwardLets_evaluates`, `forwardLets_primal`, `saved_function_evaluates`, `saved_function_pullback`, `saved_function_foreign_seed`, `recomputed_function_evaluates`, `recomputed_function_pullback`, `saved_eq_recomputed`, `pullback_chain_cot`, `saved_function_cot`, `site_saved_core`, `site_recomputed_core`, `site_differential_core`, `site_saved_rewrite`, `site_recomputed_rewrite`, `site_differential_rewrite`, `site_tape_rewrite` | The Core of one reverse site, under premises about its module and its operands: the forward Core binds the evaluated images, which satisfy the residual relation, the last with the coordinates of the primal value; the generated function pulls the seed back along the steps, last map first, at any points; with saved points that are the images, this is the pullback along the chain of the step programs in the site's mode; a seed over another point gives the failure value; for a map operand whose value is a composition tree of the step programs, the source call and its compiled Core evaluate to the same covector, for a pullback, a differential and a tape. Only `pullback_chain_cot` and `saved_function_cot` use the chain rule |
| `IndexedReverseCore` | `termEq_sound`, `moduleEq_sound`, `validate_iff`, `compile_fails_only_by_audit`, `generate_shape`, `generate_entries_nil_iff`, `compiled_entry_resolves`, `compiled_functions_total`, `public_resource_compiled` | Validation holds exactly when the generated module and the ledger are the compilation of the source module, so `compile` fails only when the Core audit rejects the generated module; the compilation keeps the source declarations, `main` and function headers, adds the declarations and the generated function of every entry, and leaves a module without a site unchanged; every entry resolves by its ids; the compiled module of the public path is the compilation of its executable Core, and its functions all have typed, finite evaluation. `EmittedProgram.pure_entry_compiled` proves that a build lowers it, for a program without a resource entry |
| `SmoothReverseCompiled` | `resolve_declared`, `stepsOf_declared`, `compileSite_entry`, `generate_formed`, `entry_well_formed`, `compiled_saved_entry`, `compiled_recomputed_entry`, `compiled_saved_entry_foreign_seed`, `compiled_saved_entry_cot`, `compiled_recomputed_entry_cot`, `resolve_factors`, `compileSite_term`, `compiled_rules`, `compiled_site_evaluates`, `public_resource_entries`, `public_pure_entry_computes` | Every entry of a compiled module satisfies the module premises of `SmoothReverseCore`; a call of its generated function on one map per opaque step, the points and a seed evaluates to the pullback along the chain of the step programs passed as arguments, in its mode, with saved points in the residual relation; a seed over another point gives the failure value; in coordinates this is `cot` of the composite map (chain rule). When the `let` definitions in scope agree with the activation, the maps that `resolve` reads compose to the map operand's value, and the term that `compileSite` returns evaluates as the source call; a compiled module keeps the bindings of the source declarations. Every entry of every compiled module that a public path accepts or emits satisfies `EntryComputes`. Composability of the programs stays a premise on the arguments; that consecutive steps share their objects is not proved |
| `SmoothMetrics` | `checkNondegenerate_spec`, `checkGram_sound`, `certifyNondegenerate_sound`, `checkRiemannian_spec`, `certifyRiemannian_sound`, `zero_row_not_nondegenerate`, `diag_one_zero_rejected` | An accepted certificate is an exact two-sided inverse, or an exact `L D Lᵀ` factorization with positive pivots and an inverse of `L`, whatever search produced it; diag(1, 0) has no nondegenerate evidence |
| `SmoothMetricForms` | `metric_sound`, `metric_bounded`, `nondegenerate_evidence_sound`, `riemannian_evidence_sound`, `flat_uses_declared_gram`, `sharp_requires_nondegenerate`, `sharp_rejects_riemannian`, `sharp_inverse_certified`, `flat_fiberAt`, `sharp_fiberAt`, `metricFlat_total`, `metricSharp_total`, `flat_sharp_erasure`, `metricFlat_sound`, `metricSharp_sound` | In a valid environment, metrics and evidence satisfy their checks, and the Gram matrix of a metric is within the entry bound and the matrix bound; `flat` embeds its metric's Gram matrix and `sharp` the certified inverse of nondegenerate evidence for its metric; both keep the basepoint and have their `Sound` instance |
| `SmoothMetricWeakening` | `validPrimitiveBinding_metric_insertion_of_valid`, `evalPrimitive_metric_insertion_of_valid`, `validPrimitiveBinding_metric_weakening`, `evalPrimitive_metric_weakening`, `differential_metric_free`, `cotangentPullback_metric_free` | Metric declarations at any position of a valid environment change neither the validity nor the value of any binding other than `flat` and `sharp` |
| `MetricWeakening` | `entryValid_metric_insertion`, `validEntry_metric_insertion`, `entryValid_metric_mono`, `entryValid_metric_weakening` | Metric declarations at any position of an environment with unique ids, valid or not, change the validity of no declaration other than a metric, metric evidence or a physical metric, for every table of class ranks; and every valid declaration, these included, stays valid. `EnvironmentWeakening`, under [Oracle theorems of frames and dimensions](#oracle-theorems-of-frames-and-dimensions), states the whole environment |

The compiled declaration audit checks equal evidence declarations once. The
kernel theorem `Indexed.validEnvironment_eq_once` proves that it computes
`validEnvironment`. Lean uses this `csimp` equation for executable checking,
and `validEnvironment` remains the definition that `validEnvironment_iff` and
the theorems above read. `validEnvironment` and `Indexed.Core.validDeclarations`
check that declaration IDs are distinct with `Namespace.distinctIds`, which
sorts the IDs field by field and compares neighbours. The kernel theorem
`Namespace.distinctIds_iff` proves that it decides `List.Nodup`, so both
`_iff` theorems keep their statements.

[Primitive registry evidence](#primitive-registry-evidence) lists the
theorems that cover every registry entry, the instances above included,
and the tests of every entry's lowering and wire form.

### Bridge theorems

All of these are Proved (bridge), in `VastitasBridge.Differential`.

| File | Theorems | Statement |
| --- | --- | --- |
| `Derivative.lean` | `npow_eq_pow`, `evalAt_eq_eval`, `evalAt_eq_eval_evalPoint`, `toMv_partial`, `canonical_partial`, `wellFormed_iff`, `toMv_compose`, `cot_getD` | The runtime's evaluation, partial derivative and composition are `MvPolynomial.eval`, `pderiv` and `aeval`; component `j` of `cot map x η` is `Σᵢ ηᵢ (∂ⱼ fᵢ)(x)` |
| `ChainRule.lean` | `cot_compose`, `eval_denote`, `backward_eq_cot`, `backward_eq_cot_saved`, `pullback_composite`, `pullback_eq_composite`, `smoothEqual_iff`, `pullback_comp`, `Cov.reverse_eq_pullback` | The chain rule through `pderiv_aeval`; `same` is equality of the denoted polynomial maps |
| `Frechet.lean` | `hasFDerivAt_realProgram`, `realProgram_realPoint`, `reverse_covector_eq_comp_fderiv`, `pullback_eq_fderiv_adjoint`, `pullback_covector_eq_comp_fderiv`, `pullback_getD_eq_fderiv_adjoint`, `reverse_covector_linear` | The runtime pullback, in both modes, is `η ∘ Df(x)` for mathlib's `fderiv ℝ` of the program's real map, built node by node with `HasFDerivAt.comp`; the reverse pass is therefore linear in the seed; the file does not use `ChainRule.lean` |
| `Kaehler.lean` | `kaehler_D_subst`, `kaehler_pullback_const`, `pullback_eq_kaehler_fiber`, `pullback_eq_pullbackForm_fiber`, `pullbackForm_compose`, `cot_compose_kaehler` | The runtime pullback is the fiber at `x` of the Kähler pullback Ω_{ℚ[Y]/ℚ} → Ω_{ℚ[X]/ℚ} in the `mvPolynomialBasis` bases, for one map; a second chain rule for two maps by functoriality, independent of `ChainRule.lean` and `Frechet.lean` |
| `Metric.lean` | `isUnit_gram_of_nondegenerate`, `inverse_eq_of_nondegenerate`, `sharp_flat`, `flat_sharp`, `gradient_riesz`, `posDef_of_riemannian`, `not_isUnit_diag_one_zero`, `not_posDef_lorentz`, `checkNondegenerate_lorentz` | Nondegenerate evidence makes the Gram matrix invertible; `flat` and `sharp` are inverse; `sharp` is the Riesz representation for g(v, w) = vᵀGw; Riemannian evidence makes G positive definite over ℝ |
| `Accepted.lean` | `checked_pullback_frechet`, `checked_pullback_kaehler`, `checked_differential_frechet`, `checked_gradient_riesz`, `checked_riemannian_posDef`, `checked_flat_sharp` | The comparisons above for an accepted Core node or an accepted declaration |
| `ReverseCore.lean` | `backward_eq_cot_kaehler`, `pullback_eq_cot_kaehler`, `compiled_saved_entry_cot_kaehler`, `compiled_recomputed_entry_cot_kaehler`, `compiled_saved_entry_frechet`, `compiled_recomputed_entry_frechet`, `compiled_saved_entry_fderiv_adjoint`, `compiled_recomputed_entry_fderiv_adjoint`, `compiled_saved_entry_kaehler`, `compiled_recomputed_entry_kaehler`, `compiled_entries_frechet`, `public_resource_entries_frechet`, `public_pure_entry_frechet`, `site_saved_rewrite_frechet`, `site_recomputed_rewrite_frechet`, `site_differential_rewrite_frechet`, `site_tape_rewrite_frechet`, `compiled_site_frechet`, `compiled_differential_site_frechet` | Let `F` be the chain of the step programs of a compiled entry. A call of the entry's generated function evaluates to the covector `η ∘ DF(x)` for mathlib's `fderiv ℝ`, in either mode. Its components are `cot` of the composite map and the fiber at `x` of the Kähler pullback. Every entry of every module that a public path accepts or emits does so. A source site and its compiled Core evaluate to the same covector, `η ∘ DM(x)` for the site's map value `M`. No proof uses the kernel chain rule or `pderiv_aeval` |

The theorems of `Accepted.lean` derive the hypotheses of the other files
from the checker's typing of one node (`Typing.HasType`) together with the
types of its operand values and, for metrics, from `env.Valid`. Operand
evaluation and operand typing (`PrimitiveValuesHaveTypes`) stay premises, as
in the oracle's `core_*` theorems. The Kähler comparison is stated for one
map; `checked_pullback_kaehler` reaches programs through the kernel chain rule
`ChainRule.backward_eq_cot`. These theorems are not composed with whole-term preservation,
`IndexedEvaluationSafety.evaluation_total_and_typed`, which keeps its callee
contracts (`CallReturns`), allocation uniqueness and freshness as premises.
The [acceptance map](stage3-acceptance.md#bridge-hypotheses-discharged)
states the premises of each theorem.

The theorems of `ReverseCore.lean` start from the oracle's
`SmoothReverseCompiled.compiled_saved_entry` and `compiled_recomputed_entry`,
which use the stepwise pullback. The Fréchet theorems add
`pullback_covector_eq_comp_fderiv`. The other theorems add
`backward_eq_cot_kaehler`, which proves `F.reverse x η = cot F.denote x η` from
`cot_compose_kaehler`. The import closure of the file contains the oracle's
`SmoothCalculus`, so the independence from the chain rule concerns the
constants that the proofs use. `lean-bridge/Audit.lean` walks those constants.
It fails if one reaches a chain-rule theorem of `ChainRule.lean` or of the
oracle, `pullback_chain_cot` included, or `pderiv_aeval`. Two positive
controls, `compiled_saved_entry_cot` and `checked_pullback_kaehler`, must
reach one.

The site theorems compose the oracle's `site_saved_rewrite`,
`site_recomputed_rewrite`, `site_differential_rewrite`, `site_tape_rewrite`
and `compiled_site_evaluates` with `pullback_covector_eq_comp_fderiv`. They
reach the map value `M` of the source site, not only the chain of the step
programs. `compiled_site_frechet` covers the pullback sites that
`compileSite` compiles, and `compiled_differential_site_frechet` the
differential sites, under the premises of `compiled_site_evaluates`. The direct
tape form `backward(linearize(M, x), η)` has the local theorem only, and a
tape bound by a `let` has no Fréchet theorem.

Premises on the arguments of the call stay. There is one smooth map per opaque
step, and the arguments evaluate to those maps, the points and the seed. For a
saved site, the saved points satisfy the residual relation. The chain is well
typed from `n` to `m` coordinates, and the seed lies over the image with `m`
components. The Fréchet theorems also need an input point with `n`
coordinates.

### Tested, not proved

- The source checker's diagnostics, including the `E_ENDPOINT` roles, and
  raw-wire and tampered-Core rejection: `tests/smooth_differential.lean` and the
  kernel regressions `SmoothObjectRegression`, `CotangentRegression`,
  `MetricFormRegression` and `SmoothRuntimeRegression`.
- Byte identity of the generated code of a `differential` caller with and
  without metric declarations.
- Agreement with the independent Python references in the real plane:
  `VastitasAlgebraTest.SmoothReferenceRegression` with
  `tests/fixtures/smooth-differential.json`.
- That `invert?` and `ldl?` find a certificate for every invertible or
  positive-definite Gram matrix. Soundness does not depend on it.
- That the [matrix bound](appendix/limits.md#smooth-metrics) limits the size
  of a certificate and the work of its search and check. This follows from
  Hadamard's inequality, which no Lean theorem here states. Soundness does
  not depend on it. `MetricFormRegression` and `tests/smooth_differential.lean`
  check that a metric beyond the bound is rejected before any certificate is
  computed, and that a dense 16 × 16 metric close to the bound is certified
  within a time limit.
- The lowering and the wire form of every primitive, and the diagnostics of
  rejected primitive calls: see
  [Primitive registry evidence](#primitive-registry-evidence).
- Native execution of the acceptance example and its mutations.
- Native stack use of the [stack-safe runtime code](#stack-safe-runtime-code).
  The equalities are proved. That the replacements run as loops is a property
  of the C code that Lean emits. Native tests of
  `tests/smooth_differential.lean` cover it: a chain of 2¹⁸ nodes through
  evaluation, both pullback modes, a tape, `same` and `composite`; an 18-fold
  composite of t ↦ t²; `same` on 19 squarings nested on the left; and a
  composite with 130130 terms. The recomputing mode runs 2¹⁸ nodes on a chain
  that is deep in `after`, and 2¹⁰ nodes on one that is deep in `before`,
  where its time is quadratic. A test of `tests/affine_geometry.lean` composes
  19 squarings of a presented affine line, nested on the left.
  `SmoothRuntimeRegression` compares the replacements with folds over a list
  of maps on three shapes of one chain.
- Compiled reverse Core:
  - the generated Core of the acceptance example and of the corpus packages
    where a branch chooses the map or a tape crosses a function
    (`tests/reverse_core.lean`);
  - the forged modules, the value of each compiled site against its source
    call, and the budgets (`ReverseCoreRegression`);
  - the generated code, byte for byte (`tests/emit_golden.lean`), and the
    native fixtures `smooth_reverse_programs` and `smooth_reverse_extended`.
- Compiled reverse Core as a whole module. The kernel regressions compare
  the result of `main` before and after the compilation: of the acceptance
  example (`VastitasAlgebraTest.ReverseExampleRegression`), of the cotangent
  fixture and of the extended module (`VastitasKernel.ReverseCoreRegression`).
  The corpus packages (`tests/reverse_core.lean`) run only compiled, natively,
  and their results are compared with values derived by hand; some of their
  observations compare a compiled site with one that keeps the runtime reverse
  pass. The regressions compare single sites with their source calls only on
  the closed sites of the cotangent fixture, a hand-built Core program that
  differs from the acceptance example.
- The oracle proves that the term at each compiled site evaluates as its
  source call (`compiled_site_evaluates`). Applying it inside a rewritten
  function needs six facts that no theorem discharges, and that only the
  comparisons above test. Its premise that the module keeps the source
  bindings holds for every compiled module (`compiled_rules`). The six facts:
  - the `let` definitions in scope agree with the activation (`DefsAgree`);
  - the operands read no symbol that the compilation binds;
  - `rewrite` places the term that `compileSite` returns at the site of the
    rewritten body;
  - the ledger entries before the site are well formed (`EntryWellFormed`);
  - the map operand evaluates to a well-typed program;
  - the source call of the theorem is the call with the same operands, which
    the compilation has already rewritten, evaluated in the compiled module.
- A tape passed to another function: that function keeps the runtime reverse
  pass, `tests/reverse_core.lean`. A tape bound by a `let` over a call result or
  a branch value also keeps it; no test covers that case.
- Chain-rule independence is checked, not proved: `scripts/check_chain_rule_free.lean`
  walks the constants of each theorem that the
  [compiled reverse Core specification](spec/reverse-core.md) states without the
  chain rule. The oracle's import closure contains `SmoothCalculus`, so the
  check is on constants, not on imports.

Native refinement of generated code, both source parsers and the Lean-to-C
toolchain are outside these claims, as for the rest of the compiler.

<a id="frames-and-physical-dimensions"></a>

## Frames and physical dimensions

**Components of the current route.** The theorems of this section are about
the frame runtime, the checks of frame and physical-dimension declarations,
the registry entries of the frame bindings and accepted Core nodes, which the
routes use. No theorem of this section takes the `CheckedInput` of an entry
point. The bridge theorems read these kernel and oracle definitions.

The frame primitives run on `lean-kernel/VastitasKernel/FrameRuntime.lean`,
which the checker and generated programs share and which imports only
`SmoothRuntime`. `FrameDeclarations.lean` checks frame declarations, and
`NatureDimension.lean` the declarations of `nature::dimension`.
`Entry.Valid` of `IndexedValidity.lean` calls both checks. The
[acceptance map](stage4-acceptance.md) links each acceptance condition to the
evidence below. The status words are those of
[How to read this chapter](#how-to-read-this-chapter).

The proofs keep three kinds of claim apart:

- The **oracle** states structural facts about the kernel's definitions:
  what an accepted declaration satisfies, what the frame runtime computes,
  which runtime value an accepted Core node evaluates to, and which
  declarations and bindings a weakening leaves unchanged. Its derivative is
  the formal partial derivative of polynomials, and its matrices are lists of
  rows of rationals.
- The **bridge** states what these values mean in Mathlib: an accepted frame
  is a `Basis` of ℝⁿ at every real point, an array is `Basis.repr`, a frame
  matrix is `LinearMap.toMatrix` of the Fréchet derivative, a transition is
  `Basis.toMatrix`, and a Gram matrix in a frame is
  `LinearMap.BilinForm.toMatrix`.
- **Tests** are evidence for the diagnostics, the wire, the generated code,
  the agreement with the Python reference and native execution. They prove
  nothing for all inputs.

### Oracle theorems of frames and dimensions

All of these are Proved (oracle). Names are relative to `VastitasOracle`.

| Module | Theorems | Statement |
| --- | --- | --- |
| `FrameDeclarations` | `polyMul_ok`, `polyMatMul_ok`, `products_ok`, `matrixAt_plainMatMul`, `matrixAt_constant`, `checkMatrices_sound`, `checkFrame_sound`, `frame_sound`, `dependent_rows_not_inverse`, `Examples.singular_rejected`, `Examples.diagonalX_rejected`, `Examples.shear_wrong_inverse_rejected`, `Examples.point_frame_accepted`, `Examples.skew_accepted` | A product within the work budget, which is charged an upper bound of its multiplication steps before it is computed, is the plain product of polynomial matrices, and evaluation at a point is a ring map on matrices. An accepted frame declaration names a frame family at a declared smooth object of dimension n, and its matrices P and Q are n × n canonical polynomial matrices with P(p)·Q(p) = Q(p)·P(p) = I at every point p, for a constant and for a polynomial frame. Two dependent rows have no inverse, so `columns((1, 2), (2, 4))` and `columns((x, 0), (0, 1))` are rejected with every inverse |
| `FrameRuntime` | `adequacy`, `transition_laws`, `pairing_invariant`, `pairing_frame_wrong_point`, `frameMatrix_eq`, `frameMatrix_congr`, `frameMatrix_natural`, `frameMatrix_decode`, `coapply_eq_pullback`, `roadmap_identity`, `jacobianAt_compose`, `frameMatrix_compose`, `point_dependent_frames`, `degenerate_frames`, `gram_in_frame`, `frameGram_transport`, `contraction_endpoints`, `Examples.doubleX_at_image`, `Examples.doubleX_other_point`, `Examples.rankOne_in_skew`, `Examples.point_adequacy` | For frames that are invertible at their points: decoding and encoding are inverse, for vectors and covectors, and the failure value stays the failure value; the transition laws; the pairing does not depend on the frame and reads (0, 0) over two points; a frame matrix is Q_c(F(p))·J(p)·P_b(p), with the target frame read at F(p); change of frame M′ = T·M·T′; both arrays decode to the Jacobian; coapply in frames is the `pullback` of the smooth runtime, in either mode; the chain rule in frames; the Gram matrix in a frame is Pᵀ·G·P with its transport law; apply, coapply and compose give the failure value for mismatched points |
| `FramePrimitives` | `frameArray_has_type`, `frameMatrix_has_type`, `frameDeclared_spec`, `frameDeclared_object`, `encode_typed`, `decode_typed`, `frameMatrix_runtime_typed`, `transition_typed`, `apply_typed`, `coapply_typed`, `compose_typed`, the `_association`, `_shape`, `_total` and `_sound` theorems of the thirteen frame bindings, `frameVector_erasure` | A frame array and a frame matrix have their own types, never a fiber type. A valid binding embeds each frame as it is declared. The runtime keeps the lengths of arrays and matrices without any inverse identity. Each frame binding has its association, its operand list, typed totality and its `Sound` instance, which `IndexedSemantics.registry_sound` cites. The associations fix the frames statically: a map's source frame equals its array's frame, the middle frames of a composite are equal, a pairing has one frame, and a component or entry index is below the dimension of its frame |
| `FrameCore` | `DeclaredFrame.checked`, `DeclaredFrame.unique`, `frame_runtime_operations`, `frame_bindings_environment_free`, `core_frame_encode`, `core_frame_decode`, `core_frame_vector`, `core_frame_matrix`, `core_frame_matrix_lowerings`, `core_frame_transition`, `core_frame_apply`, `core_frame_coapply`, `core_frame_compose`, `core_frame_pairing`, `core_frame_component`, `core_frame_entry`, `core_frame_equal`, `core_frame_at`, `core_frame_matrix_compose`, `frameMatrix_node_rows`, `frameMatrix_point_coordinates`, `core_frame_chain_rule_terms` | An accepted Core node of each frame binding evaluates to the `FrameRuntime` or `SmoothRuntime` operation on its operand values and on the declared matrices of its frames, with its checked type. For `frame_matrix(compose(g, f), p)` the program is the node `Program.compose G F`, never an expanded composite. The erased evaluator applies the same operations, and every frame binding except `frame_vector` evaluates the same in every environment |
| `FrameWeakening` | `frame_weakening_binding`, `frame_weakening_entry`, `frame_weakening_binding_of_valid`, `frame_weakening_entry_of_valid`, `stage3_bindings_frame_free`, `metric_bindings_frame_free`, `frame_bindings_metric_free` | Frame declarations at any position of an environment with unique ids change the validity of no binding that names none of them, the value of no binding, and the validity of no declaration, for every table of class ranks. No frame binding reads a metric declaration, so the metric-free statements of `SmoothMetricWeakening` hold with the frame bindings |
| `NatureDimension` | `sameDimension_iff`, `checkBaseDimension_iff`, `checkQuantity_iff`, `checkReading_iff`, `checkScale_iff`, `valid_quantity`, `valid_reading`, `valid_scale`, `scaleMonomialValue_sound`, `entryValues_euclidean`, `entryValues_gram`, `entryValues_normalized`, `physicalMetric_sound`, `valid_physicalMetric`, `euclidean_sound`, `euclidean_rejected`, `normalized_rejected_of_kind`, `consistentValue_bounded`, and the `Roadmap` instances `euclidean_check_rejected`, `euclidean_invalid`, `scaled_accepted`, `interpreted_valid`, `mismatch_rejected`, `wrong_dimension_rejected`, `minkowski_accepted`, `normalized_accepted`, `wavelength_rejected`, `wavelength_rows_accepted` | A dimension is an element of the free abelian group on the base dimensions. Each declaration check means what ADR 0002 §3 states. An accepted physical metric evaluates, with the magnitudes of its scales, to the Gram matrix of its metric, and every term with a nonzero entry has one dimension. The Euclidean metric under a coordinate of dimension L and one of dimension T is rejected, whatever its declared value. `normalized` needs scales of exactly the kinds of the coordinates. The common dimension of an accepted metric has every exponent within `dimensionExponent`. The kernel evaluates the roadmap example (`decide +kernel`) |
| `NatureWeakening` | `entryValid_nature_insertion`, `validEntry_nature_insertion`, `validPrimitiveBinding_nature_insertion`, `evalPrimitive_nature_insertion`, their `_of_valid` forms, `entryValid_nature_weakening`, `validPrimitiveBinding_nature_weakening`, `evalPrimitive_nature_weakening`, `metric_nature_free`, `metric_valid_with_reading`, `flat_sharp_nature_free` | Nature declarations at any position of an environment with unique ids, and at its end without that premise, valid or not, change the validity of no non-nature declaration, for every table of class ranks, and the validity and the value of no binding, `flat` and `sharp` included. A non-nature declaration is one that `NatureCheck` leaves out: every declaration but a base dimension, a quantity, a reading, a scale, a physical metric and the conventions, models, calibrations, datasets and comparisons of physical models, whose checks read readings, fields and averages. Nature declarations can change each other's validity: a 17th base dimension makes every base dimension invalid, because a program declares at most 16 (`dimensionBases`). A std metric with its evidence is valid with and without any reading of its object and any interpretation of it |
| `ClassRanks` | `classRanks_insert_nonclassification`, `classRanks_append_nonclassification`, `classRanks_eq`, `rankLoop_stable` | Entries that are no classifications, at any position of an environment, leave its table of class ranks unchanged, as a list, with no hypothesis on ids. A rank pass skips them, and a loop with more fuel ends in the same table |
| `EnvironmentWeakening` | `environment_frame_insertion`, `environment_nature_insertion`, `environment_metric_insertion`, `environment_spectral_insertion`, `environment_gluing_insertion`, `environment_nature_mono`, `environment_metric_mono`, `entryValid_frame_ranks`, `entryValid_nature_ranks`, `entryValid_metric_ranks`, `entryValid_spectral_ranks`, `entryValid_gluing_ranks` | A whole environment with added declarations of one profile, at any position, is valid exactly when the environment without them is valid, each added declaration is valid, the ids are unique and there are at most 4096 entries. For frames this has no premise; for nature, metric, spectral and gluing declarations the premise is that no other declaration reads the profile. Without that premise, valid nature declarations and valid metric declarations keep a valid environment valid. An entry that does not read the profile is as valid with the class ranks of the one environment in that environment as with those of the other in the other |
| `FrameAcceptance` | `declared_invertible`, `c4_adequacy`, `c5_transitions`, `c6_pairing`, `c7_two_frame_pairs`, `c8_same_accepted_core`, `c9_point_dependent`, `c10_contraction`, `c11_degenerate`, `c12_gram`, `c13_weakening`, `c16_nature_declarations`, `c17_dx2_dt2_rejected`, `c18_scaled_metric`, `c19_kinds` | One theorem per acceptance condition that the oracle states, about accepted programs: each composes a theorem of `FrameCore`, which names the value that an accepted node computes, with a theorem of `FrameRuntime`, which says what that value is. A valid environment makes every embedded frame invertible at the dimension of its object (`declared_invertible`), and C7 and C9 name that dimension of the source object. The rows of dimensions are about the declarations of a valid environment and about the roadmap environment |

`SmoothMetricWeakening` excludes no frame binding from `MetricFree`: each
reads its embedded frames, never a metric declaration.
`SmoothJacobian.registry_reverse_sound` covers the frame bindings by name.
Their derivative rule is `none`: `frame_matrix` runs the recomputing reverse
pass inside its call, so compiled reverse Core does not open it.

### Bridge theorems of frames

All of these are Proved (bridge), in `VastitasBridge.Differential`.
`lean-bridge/Audit.lean` requires each name.

| File | Theorems | Statement |
| --- | --- | --- |
| `FramePrerequisites.lean` | `frameBasis`, `frameBasis_apply`, `frameBasis_repr`, `frameBasis_dualBasis_repr`, `toMatrix_frameBasis`, `frameBasis_toMatrix_frameBasis`, `transition_self`, `transition_trans`, `transition_mul_transition`, `transition_mulVec`, `frameMatrix_change`, `pairing_frame`, `bilinToMatrix_frameBasis`, `bilinToMatrix_frameBasis_transport`, `gram_transport`, `posDef_frameGram`, `isUnit_frame`, `matrix_map_mul_eq_one`, `polyFrame_eval`, `polyFrame_realEval` | Pure Mathlib over a commutative ring: a pair of mutually inverse matrices is a basis whose coordinate map is v ↦ Q·v and whose dual coordinates are Pᵀ·α; `LinearMap.toMatrix` in two frames is Q′·J·P; the transition laws and the change of frames; pairing invariance; the Gram matrix in a frame is Pᵀ·G·P, with its transport and positive definiteness; a polynomial frame with a polynomial inverse is a basis at every rational and real point |
| `Frame.lean` | `frameAt_of_inverse`, `frameAt_apply`, `frameAt_repr`, `frame_basis`, `polyMatrix_mul_eq_one`, `frameAt_eq_realFrame`, `frame_realBasis`, `encodeTangent_repr`, `decodeTangent_sum`, `encodeCotangent_repr`, `decodeCotangent_sum`, `frameMatrix_eq_toMatrix_fderiv`, `frame_arrays_same_map`, `frameMatrix_comp_toMatrix`, `transition_eq_basis_toMatrix`, `pairing_in_frame`, `flat_in_frame_bilin`, `gram_transport_frame`, `posDef_gram_in_frame` | The kernel's lists read as real matrices: an accepted frame declaration is a basis of ℝⁿ at every real point; encoding is `Basis.repr` and its dual; decoding is the linear combination of the frame vectors; a frame matrix is `LinearMap.toMatrix` of `fderiv ℝ` of the program's real map, from the source frame at p to the target frame at F(p); two frame pairs decode to the same map; the frame matrix of a composite program is the product of the matrices of its nodes; a transition is `Basis.toMatrix`; the pairing in a frame is α ⬝ᵥ v; lowering in a frame is `LinearMap.BilinForm.toMatrix`, and Riemannian evidence stays positive definite in every frame |
| `AcceptedFrames.lean` | `declared_frame_inverse`, `declared_frame_columns`, `accepted_frame_matrix_operands`, `checked_frame_matrix_fderiv`, `checked_frame_arrays_same_map`, `checked_frame_chain_rule`, `checked_frame_encode_repr`, `checked_frame_encode_dual_repr`, `checked_gram_in_frame` | The comparisons above for an accepted Core node: its map is a program checked as ℝⁿ → ℝᵐ, its point has n coordinates, its frames are the declared ones and are invertible at every point, and its value is the Mathlib matrix of the Fréchet derivative of the program that checked Core builds. For `frame_matrix(compose(g, f), p)` the matrix is that of DG(F(p)) ∘ DF(p). Each `checked_` theorem also states that vector j of each frame basis in it is column j of the declared matrix at the point, so the basis is the declared frame and not the standard basis that `frameAt` gives for matrices that are not inverse. `declared_frame_inverse`, `declared_frame_columns` and `checked_gram_in_frame` are stated for valid environments and name no Core node: a declared frame is invertible at every point, and Riemannian evidence is positive definite in every frame of its object and lowers an array in the frame by its Gram matrix there. Transitions and pairing have the runtime-level theorems of `Frame.lean` only |

The node theorems of `AcceptedFrames.lean` derive the hypotheses of `Frame.lean`
from a valid environment, the checker's typing of one node
(`Typing.HasType`) and the types of its operand values, through the oracle's
`FrameCore` theorems and `DeclaredFrame.checked`. Operand evaluation and
operand typing (`PrimitiveValuesHaveTypes`) stay premises, as in the oracle's
`core_frame_*` theorems. They are not composed with whole-term preservation,
`IndexedEvaluationSafety.evaluation_total_and_typed`.

### Independence from the kernel chain rule

A frame matrix takes its rows from the recomputing reverse pass of the
program value. There is no pushforward. The theorems differ in how they read
those rows:

- The oracle's `FrameRuntime.frameMatrix_eq` reads them as the rows of the
  Jacobian matrix through `SmoothCalculus.backward_eq_cot`, a chain-rule
  theorem of the oracle. So do the oracle theorems that rest on it:
  `frameMatrix_natural`, `frameMatrix_decode`, `coapply_eq_pullback`,
  `roadmap_identity`, `point_dependent_frames`, `degenerate_frames`,
  `frameMatrix_compose`, which also uses `SmoothCalculus.evalAt_partial_subst`,
  and the rows C7, C8, C9 and C11 of `FrameAcceptance`.
- The bridge's frame-matrix theorems read the reverse pass through
  `reverse_covector_eq_comp_fderiv` of `Frechet.lean`, and not through
  `frameMatrix_eq`: `realVec_reverse`, `frameMatrix_eq_toMatrix_fderiv`,
  `frame_arrays_same_map`, `frameMatrix_comp_toMatrix` and the
  `checked_frame_*` matrix theorems. `checked_frame_chain_rule` is Mathlib's
  chain rule for the real programs, read through `LinearMap.toMatrix_comp`.
  `lean-bridge/Audit.lean` walks the constants of these seven theorems and
  fails if one reaches a chain-rule theorem of `ChainRule.lean` or of the
  oracle, or `pderiv_aeval`. A positive control requires that
  `FrameRuntime.frameMatrix_eq` reaches `SmoothCalculus.backward_eq_cot`.
- Adequacy, the transition laws, pairing invariance, the Gram matrix in a
  frame, the declaration checks, both weakenings and the theorems of
  physical dimensions involve no reverse pass.

As for compiled reverse Core, the import closure of the bridge contains the
oracle's `SmoothCalculus`, so the independence concerns the constants that
the proofs use, not the imports.

### Hypotheses and gaps of the frame proofs

- **Operand evaluation and typing.** Every accepted-node theorem, in the
  oracle and in the bridge, keeps the premises that the leaf operands
  evaluate, at some fuel, to values of their checked types. `c8_same_accepted_core`
  uses evaluation at every large enough fuel (`IndexedEvaluation.Evaluates`).
- **Choices that typing does not fix.** Where the program text chooses a
  frame, the statement says which: `frame_encode(frame_decode(a))` in C4 and
  the Gram composites of C12 encode in the frame they decoded from, and the
  two terms of C8 name the same outer frames.
- **Whole environments.** `environment_nature_insertion` and
  `environment_metric_insertion` state both directions for an environment
  whose other declarations read none of the added ones. In general only one
  direction holds (`environment_nature_mono`, `environment_metric_mono`): a
  declaration that names a removed one is invalid without it.
- **Not stated for evaluated terms.** C13 and the rows of dimensions are
  about declarations and bindings; C12's transport law is stated for the
  value of a transition node, not between two evaluated composites.

### Frames and dimensions: tested, not proved

- The diagnostics of frame and physical-dimension declarations and of
  rejected frame calls, including the `E_ENDPOINT` messages that name both
  frames: the kernel regressions `FrameDeclarationRegression`,
  `FrameRegression` and `NatureRegression`, and `tests/stdlib_frames.lean`,
  `tests/nature_dimension.lean`, `tests/frame_primitives.lean` and
  `tests/frame_dimension_declarations.lean`.
- Raw-wire and tampered-Core rejection: the same regressions and
  `tests/protocol_shape.lean`.
- That the search of `SmoothDeclarations.invert?` finds the inverse of every
  invertible constant frame. Soundness does not depend on it: the kernel
  checks the inverse again.
- That a frame or a physical metric beyond its limits is rejected before the
  expensive step, and that the limits bound the work of the checks.
- Agreement with the Python reference in the real plane:
  `VastitasAlgebraTest.FrameReferenceRegression` with
  `tests/fixtures/frames.json`, which `scripts/frame_reference.py` writes.
- Byte identity of the generated code with and without nature declarations
  (`generated_code_is_byte_identical_without_the_nature_declarations`).
- The generated code of the frame primitives, byte for byte
  (`frame_programs_match_the_emit_fixtures` in `tests/emit_golden.lean`), and the
  native fixture `frame_programs` of `scripts/check_indexed_native.sh`.
- That the two arrays of one map in two frame pairs differ, which the
  acceptance programs observe and no theorem states: for some frames they
  coincide.
- Native execution of the acceptance programs and their mutations.

Exact rationals inside `frameMatrix` are not bounded; their growth, and the
cost of one interpreted reverse run per row, are a recorded gap of the
[acceptance map](stage4-acceptance.md#gaps).

## Official replay of a signed entry

For the flat `ExitStatus.vast` fixture, `VastitasQualification.ExitAdmission.observesArtifact` proves
that public `Emission.check` accepts its protocol 10 input and returns the
specified executable artifact. The theorem relates the Core result, both
MidIR phase results and the actual function revision to the 562 output bytes
and exit status 255. The retained macOS arm64 run elaborated and officially
replayed 32 named modules for the 374 bytes of an earlier emitter. The release gate also requires general per-input
verification and authentication of the exported declaration environment.
[Fixture proof](https://github.com/MGYamada/Vastitas/blob/main/experiments/compiler_validation/official_exit/PublicArtifact.lean) · [Replay measurements](https://github.com/MGYamada/Vastitas/blob/main/experiments/compiler_validation/official_exit/results/macos-arm64-artifact.json)

## Exact real and complex coordinates

The Oracle defines `RR` as the quotient of rational Cauchy sequences by
eventual closeness at every positive rational tolerance. `CC` pairs two such
real coordinates. Pointwise sequence addition and negation descend to the quotient
and give additive commutative groups on `RR` and `CC`. The embedding of a pair
of rationals into `CC` preserves zero, addition and negation and is injective.
The Bridge identifies the same sequence quotient with the Mathlib real numbers
and the pair with the complex numbers. It proves that addition, negation,
multiplication, conjugation and totalized inversion on the rational coordinates
agree with their complex operations. The selected exact ring and field evidence
and its connection to public affine charts remain open.
[Realization evidence](spec/compiler-ir.md#compiler-ir.realization)

## Spectral observations

**Components of the current route.** The theorems of this section are about
the spectral runtime, the checks of spectral declarations, the registry
entries of the spectral bindings and accepted Core nodes, which the routes
use. No theorem of this section takes the `CheckedInput` of an entry point.
The bridge theorems read these kernel and oracle definitions.

The spectral observations run on
`lean-kernel/VastitasKernel/SpectralRuntime.lean`, which the checker and
generated programs share and which imports only `FrameRuntime`, and through
it `SmoothRuntime`. `SpectralDeclarations.lean` holds the checks of free
modules, endomorphism fields, spectra and branches, the producer of the
spectral pair and the invariants; `IndexedSpectralSource.lean` elaborates
the declarations, invariants and observations; `IndexedSpectralContracts.lean`
and `IndexedSpectralRegistry.lean` hold the contracts and the registry
entries of the bindings. `Entry.Valid` of `IndexedValidity.lean` calls
`checkFreeModule`, `checkEndomorphism`, `checkSpectrum` and `checkBranch`.
The [acceptance map](stage5-acceptance.md) links each acceptance condition to
the evidence below, and [Spectral observations](language/spectral-observations.md)
states the rules. The status words are those of
[How to read this chapter](#how-to-read-this-chapter).

The proofs keep three kinds of claim apart:

- The **oracle** states structural facts about the kernel's definitions:
  what an accepted declaration satisfies, what the spectral runtime
  computes, which runtime value an accepted Core node evaluates to, and
  which declarations and bindings a weakening leaves unchanged. Its
  statements over a ring hold in every `Lean.Grind.CommRing` that receives
  the rationals (`SmoothCalculus.RatHom`), so that the bridge can read them
  at ℝ or at `MvPolynomial`. Its matrices are lists of rows, and its
  derivatives are formal partial derivatives of polynomials.
- The **bridge** states what these values mean in Mathlib: the checked χ is
  `Matrix.charpoly` of the field, a trace power is `Matrix.trace` of the
  power, a root of χ at a real point is an eigenvalue, the gap witness makes
  χ′ a unit in the localization, the Daleckii–Krein derivative has its
  typed Hermitian lift and its cotangent action, the emitted reverse Core of
  an accepted symmetric trace power computes that cotangent under the
  premises of the compiled reverse entries, and an accepted branch
  differential is the derivative of every differentiable branch through its
  point, which the theorem takes as a hypothesis.
- **Tests** are evidence for the diagnostics, the wire, the generated code,
  the agreement with the Python references, the completeness of the
  producer and native execution. They prove nothing for all inputs.

### Oracle theorems of spectral observations

All of these are Proved (oracle). Names are relative to `VastitasOracle`.

| Module | Theorems | Statement |
| --- | --- | --- |
| `SpectralAlgebra` | `evalIn_eq_of_sub_eq_nil`, `evalIn_extend`, `evalIn_liftT`, `evalIn_tCoefficient`, `sub_ok`, `detPoly_ok`, `addDiagonal_ok`, `matrixPolynomial_ok`, `matrixPower_ok`, `tracePower_ok`, `identities_ok`, `evalIn_detPoly`, `evalIn_plainDet`, `evalMatrix_plainMatMul`, `evalMatrix_plainPower`, `evalIn_tracePoly`, `evalIn_tracePower`, `evalMatrix_plainMatrixPolynomial`, `evalMatrix_charMatrix`, `ringEntry_ringMatMul`, `ringTrace_eq` | A checked identity `Poly.sub p q = []` gives p(z) = q(z) at every point of every such ring. A polynomial of A read in A[t] keeps its value, and a polynomial of A[t] is Σₖ pₖ(x) tᵏ. A budgeted computation that succeeds is its unbudgeted counterpart, so the budget only adds `E_LIMIT`. Evaluation is a ring map on the cofactor determinant `ringDet`, matrix products and powers, traces, Horner's rule and tI − H. A product entry and a trace are finite sums of entries |
| `SpectralDeclarations` | `checkModule_sound`, `checkRows_sound`, `checkCertificate_sound`, `SpectralValid.characteristic_eq_det`, `SpectralValid.adjugate_eq`, `SpectralValid.adjugateTrace_at`, `SpectralValid.cayleyHamilton_at`, `SpectralValid.idempotence_at`, `SpectralValid.jacobi_at`, `SpectralValid.charCoefficient_at`, `checkWitness_sound`, `WitnessValid.gap_at`, `SpectralValid.unit_at`, `SpectralValid.derivative_ne_zero`, `SpectralValid.slopeAt_ne_zero`, `checkFreeModule_sound`, `checkEndomorphism_sound`, `checkSpectrum_sound`, `checkBranch_sound`, `endomorphism_sound`, `spectrum_sound`, `branch_sound`, `tracePowerImage_sound`, `tracePowerImage_at`, `charCoefficientImage_sound`, `invariant_sound`, `Examples.certify_rows`, `Examples.stage5_valid`, `Examples.stage5_witness_valid`, `Examples.trace_square`, `Examples.trace_square_at`, `Examples.origin_off_chart`, `Examples.unit_gap_no_witness` | An accepted free module has 1 to 4 distinct basis names, an accepted field is an n × n matrix of canonical polynomials of its object for the rank n of its module, with Hᵢⱼ = Hⱼᵢ when declared `symmetric`. The fiber coordinate of an accepted spectrum is an identifier that is no coordinate of its object and no basis name of its module. An accepted certificate satisfies the seven identities exactly: χ = det(tI − H) by the cofactor recursion, (tI − H)·adj = χ·I, adj·(tI − H) = χ·I, tr adj = χ′, χ(H) = 0, adj² − χ′·adj = Q·χ and ∂ᵢχ + tr(adj·∂ᵢH) = 0. An accepted gap witness gives W·χ′ − gᵉ = Q·χ at every point, so where χ = 0 and g has an inverse u, χ′ has the inverse W·uᵉ, and over ℚ χ′ ≠ 0 at a branch point. An accepted invariant is tr(H(x)ᵏ) with 1 ≤ k ≤ 8 at every point of every ring, or the coefficient of tⁱ in χ with i ≤ n. For the field of the example the elaboration's certificate is decided, its trace square is 2x² + 2y², every localization that `checkWitness` accepts for its χ vanishes at the origin, and the localization 1 has no gap witness for that χ at all: at (0, 0, ε) in the dual numbers χ = ε² = 0 and g = 1, so χ′ = 2ε would be a unit |
| `SpectralRuntime` | `onBranch_iff`, `branch_some_iff`, `branchDifferential_fits`, `projectorEntry_eq`, `projectorEntry_ne_failure_iff`, `off_chart_bottom`, `projector_idempotent`, `projector_trace_one`, `adjugate_eigen`, `projector_eigen`, `projector_commutes`, `eigenvector_exists`, `branchDifferential_implicit`, `branchDifferential_hellmann_feynman`, `evalMatrixPoly_eq`, `annihilates_iff`, `annihilates_char`, `Examples.scalar_jordan_regression` | For an accepted spectrum and branch: the differential and the eigenprojector are defined exactly where g(p) ≠ 0 and χ(p, t) = 0, a projector entry, which the runtime computes from the one requested entry of the adjugate, is the entry of the projector matrix and a rational exactly there and in range, the differential lies over p with one component per coordinate, and off the chart every fiber is ⊥ and every entry `(0, 0)`. On the branch P·P = P (identity 5), tr P = 1 (identity 3), H(p)·P = t·P (identity 2) and P·H(p) = t·P (identity 2 on the other side), and a column with Pⱼⱼ ≠ 0 is an eigenvector, so no determinant theory is needed. The components of the differential satisfy cᵢ·χ′ = −∂ᵢχ and cᵢ = tr(P·∂ᵢH(p)) (Jacobi's formula), built from the evaluated partial derivatives, never from `cot`. f(H(p)) is Horner's rule over the evaluated matrix, and χ annihilates every fiber. 2I and the Jordan block, and 0 and N, have valid certificates with equal χ and equal trace powers for every power, and t − 2, or t, annihilates one and not the other |
| `SpectralPrimitives` | `branchDifferential_typed`, `spectralInvariantValid_constant`, the `_association`, `_shape`, `_total` and `_sound` theorems of the six spectral bindings | Each spectral binding has its association, its operand list, typed totality and its `Sound` instance, which `IndexedSemantics.registry_sound` cites. A spectral invariant is a declared smooth map with no operands; the observations take a point of the object of their spectrum or branch, and the branch observations a value of the declared line from the same 0-dimensional source; `branch_differential` returns ⊥ or a covector over the point with one component per coordinate |
| `SpectralCore` | `DeclaredEndo.checked`, `DeclaredSpectrum.checked`, `DeclaredBranch.checked`, `DeclaredEndo.unique`, `DeclaredSpectrum.unique`, `DeclaredBranch.unique`, `spectralInvariant_valid_sound`, `spectralInvariant_tracePower_at`, `spectralInvariant_charCoefficient_at`, `spectral_runtime_operations`, `spectral_bindings_environment_free`, `spectralInvariant_rule`, `compiled_invariant_step`, `core_spectral_invariant`, `core_spectral_annihilates`, `core_spectral_action_entry`, `core_spectral_on_branch`, `core_spectral_branch_differential`, `core_spectral_branch_projector` | A valid binding embeds its field, spectrum and branch as declared, down the chain branch, spectrum, field, and in a valid environment the embedded data passes the kernel's checks (`SpectralValid`, `WitnessValid`). An accepted invariant is a declared smooth map with the one image tr(H(x)ᵏ), or the coefficient, at every point of every ring; its derivative rule is `morphism` with that map, so a compiled reverse step along it is the `cotangentJacobian` of that map. An accepted call of each observation evaluates one unit of fuel later to the `SpectralRuntime` operation on the program values of its operands and the declared data. The erased evaluator applies the same operations, and every spectral binding evaluates the same in every environment |
| `SpectralWeakening` | `spectral_weakening_binding`, `spectral_weakening_entry`, `spectral_weakening_binding_of_valid`, `spectral_weakening_entry_of_valid`, `stage4_bindings_spectral_free`, `spectral_bindings_metric_free`, `spectral_bindings_frame_free`, `spectral_bindings_nature_free` | Free modules, fields, spectra and branches at any position of an environment with unique ids change the validity and the value of no binding that names none of them, the bindings of the earlier profiles included, and the validity of no declaration that names no spectral declaration (`NamesNoSpectral`: every declaration but endomorphism fields, spectra, branches, transition averages, models, datasets and comparisons), and of no free module, for every table of class ranks. The families of `std::linalg::spectral` are not among the added declarations. Every spectral binding is `MetricFree`; frame declarations change no spectral binding that names no frame, and nature declarations none |
| `SpectralAcceptance` | `c1_fields_and_modules`, `c2_spectral_pair`, `c3_scalar_jordan`, `c4_invariants`, `c4_stage5_invariants`, `s4_trace_square_gradient`, `c5_roadmap_gradient`, `c6_reverse_core_invariant`, `c8_gap_certificate`, `c9_branch_points`, `c10_branch_derivative`, `c11_eigenprojector`, `c12_degenerate`, `c13_weakening` | One theorem per acceptance condition that the oracle states, about accepted programs: each composes a declaration or Core theorem with a runtime or algebra theorem. The differential of `trace_power(H, 2)` of the example is the covector (4p₀, 4p₁) at every rational point, which `sharp` with the identity matrix as its Gram inverse maps to the vector (4p₀, 4p₁), and its accepted `differential` node computes that covector at a point with the coordinates (p₀, p₁). The values at ((3, 4), ±5) and ((1, 0), ±1), the rank-1, rank-4 and Jordan cases are decided by `decide +kernel` |

`SmoothJacobian.spectralInvariant_reverse` and the case of
`registry_reverse_sound` cover the spectral invariant by name. The
observations have the derivative rule `none`, and `SmoothMetricWeakening`
excludes no spectral binding from `MetricFree`.

### Bridge theorems of spectral observations

All of these are Proved (bridge). `lean-bridge/Audit.lean` requires each
name.

| File | Theorems | Statement |
| --- | --- | --- |
| `Analysis/DaleckiiKreinTyped.lean`, in `VastitasBridge.Analysis.DaleckiiKrein` | `dslope_comm`, `fderivCandidate_isSelfAdjoint`, `hermCfc`, `hermDerivative`, `hasFDerivAt_selfAdjoint_of_val`, `hasFDerivAt_cfc_selfAdjoint`, `matrix_hasFDerivAt_cfc_selfAdjoint`, `trPairing`, `dkCotangent`, `dkCotangent_trPairing`, `dkCotangent_trPairing_eq`, `dkCotangent_trace`, `dkCotangent_trace_pow`, `dk_cotangent_two_point`, `dk_cotangent_two_point_example` | Steps 1 and 2 of the [Daleckii–Krein plan](daleckii-krein.md#connection-to-future-vastitas-work), pure Mathlib. The divided difference is symmetric, so the derivative keeps self-adjoint directions self-adjoint, and the derivative of `cfc f` is a real continuous linear map of the self-adjoint elements. On complex Hermitian matrices `trPairing K` is X ↦ Re tr(KX), with no star on K, and `dkCotangent` pulls a covector back along the derivative. Its representative is Σ f^[s, r] P_s K P_r, which equals the order of the derivative only through `dslope_comm`. The derivative of b ↦ Re tr(bᵏ) has the representative k·aᵏ⁻¹. At diag(0, 1) with f = t³ and K = [[0, 1], [1, 0]] the representative is K, where a commuting formula gives 0 |
| `Spectral/Prerequisites.lean`, in `VastitasBridge.Spectral` | `hermAt`, `hermDeriv`, `hasFDerivAt_hermAt`, `fderiv_trace_pow_field`, `fderiv_trace_pow_field_apply`, `laplaceDet`, `det_eq_of_laplace`, `laplace_det_eq`, `charpoly_eval₂`, `implicit_branch_hasFDerivAt`, `implicit_branch_fderiv`, `implicit_branch_fderiv_eval` | Pure Mathlib. A symmetric matrix of real polynomials is a complex Hermitian matrix at each real point, with its derivative. The derivative of z ↦ tr(M(z)ᵏ) is the Daleckii–Krein cotangent of the pairing with 1, composed with the derivative of the field, with no hypothesis left. The Laplace expansion along the first row with `List.eraseIdx` is `Matrix.det`. The characteristic polynomial at the last variable is det(tI − M). If χ(x, λ(x)) = 0 near p, χ is differentiable with ∂ₜχ ≠ 0 and λ is differentiable at p, then Dλ(p) = −(∂ₜχ)⁻¹·∇ₓχ; the existence and differentiability of λ are hypotheses |
| `Spectral/Accepted.lean`, in `VastitasBridge.Spectral` | `realProgram_tracePower`, `covector_fderiv_tracePower`, `tracePower_fderiv_dk`, `checked_trace_power_dk`, `EntryFrechet.trace_power_dk`, `compiled_trace_power_dk`, `public_resource_entries_trace_power_dk`, `public_pure_entry_trace_power_dk`, `stage5_dk_gradient`, `checked_branch_differential_implicit` | Accepted Core, composed from the oracle's `SpectralCore` and `SpectralAcceptance` and the Fréchet theorems of the smooth profile. The real map of an accepted `trace_power(H, k)` is y ↦ tr(H(y)ᵏ); for a symmetric field its derivative read with a covector c is c₀ times the Daleckii–Krein cotangent of Re tr at H(y) composed with DH(y). An accepted `differential` node of it computes that covector, and every compiled reverse site of one declared step along it, in every compiled module and on the public paths, computes the seed's component times it, in both modes. For the field of the example, as a Mathlib matrix, the cotangent is (4y₀, 4y₁) at every real point; no theorem composes this with the accepted `differential` node. On the branch, an accepted `branch_differential` is the covector of `fderiv ℝ λ p` for every real λ that is differentiable at p, passes through (p, t) and keeps χ(x, λ(x)) = 0 near p; the existence of λ is not claimed |
| `Spectral/Algebra.lean`, in `VastitasBridge.Spectral` | `evalIn_ofFn`, `evalIn_ofFn_X`, `ringTrace_eq_trace`, `listMatrix_ringMatMul`, `listMatrix_ringPow`, `listMatrix_ringCharMatrix`, `ringDet_eq_det`, `toMv_tracePower`, `toMv_charPoly`, `charpoly_eq_sum`, `toMv_tCoefficient`, `realField_transpose`, `realPoly_tracePower`, `charPoly_eval_real`, `branch_mem_spectrum`, `unit_witness_localization` | The oracle's list matrices read as Mathlib matrices, and its cofactor determinant is `Matrix.det`. An accepted trace power is the trace of the k-th power of the field over `MvPolynomial (Fin m) ℚ` and over ℝ. For a valid certificate χ, with t the last variable, is `Matrix.charpoly` of the field, and its coefficients in t are those of the characteristic polynomial. χ(x, t) is the characteristic polynomial of H(x) at t, so a real zero of χ is an eigenvalue. In the localization away from g of ℚ[x, t]/(χ), the class of ∂ₜχ is a unit |

The accepted-Core theorems of `Spectral/Accepted.lean` read the reverse pass
through the Fréchet theorems of the smooth profile, not through the
kernel's chain rule: `lean-bridge/Audit.lean` adds `checked_trace_power_dk`,
`EntryFrechet.trace_power_dk`, `trace_power_dk_of_frechet`,
`compiled_trace_power_dk`, `public_resource_entries_trace_power_dk`,
`public_pure_entry_trace_power_dk` and `checked_branch_differential_implicit`
to its walk
of constants, which fails if one reaches a chain-rule theorem of
`ChainRule.lean` or of the oracle, or `pderiv_aeval`.

### Hypotheses and gaps of the spectral proofs

- **Operand evaluation and typing.** Every accepted-node theorem of the
  oracle keeps the premises that the leaf operands evaluate, at some fuel,
  to values of their checked types, as the frame theorems do. These are not
  composed with whole-term preservation,
  `IndexedEvaluationSafety.evaluation_total_and_typed`.
- **The emitted reverse Core of a trace power.** The theorems of
  `Spectral/Accepted.lean` that read it as the Daleckii–Krein cotangent are
  stated for a trace power whose endomorphism is declared `symmetric`, which
  makes the real field symmetric. The compiled and public theorems keep the
  premises of the compiled reverse entries: the arguments evaluate, the start
  point has one coordinate for each coordinate of the object, the seed lies
  over the image with one component, and for a saved site the residual
  relation holds. A site whose steps are not one declared step along the
  invariant is outside `TracePowerDK`. No theorem discharges the residual
  relation of a saved site, and none states the rule authority or the
  ownership that step 4 of the Daleckii–Krein plan asks for.
- **The gradient vector of the example.** `s4_trace_square_gradient` applies
  the runtime `sharp` to the identity matrix. No theorem reads the declared
  metric of the acceptance program, its evidence, its accepted `sharp` node
  or the dimensionless reading of the chart, so the gradient vector of
  accepted Core is tested. `c5_roadmap_gradient` takes the coordinates of
  the point as a hypothesis, and `stage5_dk_gradient`, which is outside the
  independence walk, is not composed with `checked_trace_power_dk`.
- **The branch as a function.** The oracle states the implicit-function
  form of the differential at a branch point, and
  `checked_branch_differential_implicit` states that an accepted branch
  differential is Dλ(p) for every real λ that is differentiable at p, has
  λ(p) = t and keeps χ(x, λ(x)) = 0 near p. That such a λ exists is the
  implicit function theorem, which no theorem applies: the existence of the
  branch is not claimed. The eigenprojector P is not
  identified with Mathlib's `spectralProjection`, and the resolution
  identities Σ P = I and Σ t P = H are not stated.
- **Symmetric eigenprojectors.** That P is symmetric for a field declared
  `symmetric` is observed by the acceptance program, not stated. It would
  follow from identifying the certificate's adjugate with Mathlib's
  `Matrix.adjugate`, which no theorem states. P₊ + P₋ = I is decided at
  (3, 4) only.
- **Newton's identities.** They are decided for the example only
  (`SpectralAcceptance.Stage5.newton`); no theorem relates the trace powers
  and the coefficients of χ of every field.
- **The example statements.** The theorems about the example in C8, C9 and
  C12 of the acceptance map are about its literal χ and g, not about a
  declared branch whose field has the rows of the example.
- **The module action.** f(H(p)) is Horner's rule over the evaluated list
  matrix. No theorem identifies it with Σₖ fₖ(p)·H(p)ᵏ in Mathlib or reads
  Cayley–Hamilton as Mathlib's theorem.
- **Simple eigenvalues over ℂ.** `SpectralValid.unit_at` holds in every
  commutative ring that receives the rationals, and the oracle states the
  simplicity of a rational eigenvalue (`derivative_ne_zero`). No theorem
  instantiates `unit_at` at the complex eigenvalues of a real point.
- **Weakening of the families.** `SpectralWeakening` adds free modules,
  fields, spectra and branches, not the four families of
  `std::linalg::spectral`, while the weakening theorems of the metric and
  physical-dimension profiles include their own families.
- **Whole environments.** `environment_spectral_insertion` needs that every
  other declaration names no spectral declaration (`NamesNoSpectral`). No
  theorem states that valid spectral declarations keep an environment valid
  that has others.
- **Daleckii–Krein steps 3 to 5.** The C∞ comparison, the general
  correspondence of accepted Core and pass preservation stay open; see
  [Daleckii–Krein mathematical bridge](daleckii-krein.md).

### Spectral observations: tested, not proved

- The diagnostics of spectral declarations, invariants and rejected calls:
  the kernel regressions `SpectralDeclarationRegression` and
  `SpectralRegression`, `tests/spectral_declarations.lean`,
  `tests/spectral_primitives.lean`, `tests/spectral_observations.lean`,
  `tests/stdlib_spectral.lean` and the six rejected packages.
- Raw-wire and tampered-Core rejection and the absence of certificates on
  the wire: the same tests.
- That the Faddeev–LeVerrier producer gives a certificate that passes the
  checks for every field, and that the elaboration produces the declarations
  of the example from its source. Soundness does not depend on either: the
  kernel checks every certificate.
- That the limits are reached before any identity is compared, and that a
  declaration at the limits is checked within seconds
  (`tests/spectral_limits.lean`). The budgets hold for each declaration and
  each call of a trace-power invariant, which computes its image again; no
  budget bounds a whole program.
- Agreement with the Python references: `VastitasAlgebraTest.SpectralReferenceRegression`
  with `tests/fixtures/spectral.json`, which `scripts/spectral_fixture.py`
  writes from the models of [standard étale charts](reference/geometry.md#etale-reference)
  and [finite spectral pairs](reference/algebra-and-symmetry.md#finite-spectral-reference).
- The generated code of the spectral primitives, byte for byte
  (`tests/emit_golden.lean`), and the native fixture `spectral_programs` of
  `scripts/check_indexed_native.sh`.
- Native execution of the acceptance program and its mutations, including
  the gradient of the trace of H² through the declared metric of the
  program and the symmetry of its eigenprojectors.

Exact rationals inside the observations are not bounded; their growth is
not measured.

## Physical models

**Components of the current route.** The checks of this section are about
the transition averages of `std::linalg::spectral`, the declarations of
`nature::model` and `nature::errorbar`, and the observation `average_at`.

`SpectralDeclarations.lean` holds the check of a transition average
(`checkAverage`, `checkTransitionAverage`): the trace form, the closed form
and the unit certificate. `NatureModel.lean` holds the checks of conventions
and models (`checkConvention`, `checkModel`, `predictsAverage`), and
`NatureErrorbar.lean` those of calibrations, datasets and comparisons
(`checkCalibration`, `checkDataset`, `checkComparison`), the canonical
content and the fingerprint (`canonicalContent`, `calibrationFingerprint`)
and the exact verdict (`verdict?`). `IndexedSpectralSource.lean`,
`IndexedModelSource.lean` and `IndexedErrorbarSource.lean` elaborate the
declarations and give the diagnostics, and `SpectralRuntime.averageAt` is the
runtime of the observation. `Entry.Valid` of `IndexedValidity.lean` calls the
checks. The [acceptance map](stage6-acceptance.md) links each acceptance
condition to the evidence below, and
[Physical models](language/physical-models.md) and
[Transition averages](language/spectral-observations.md#transition-averages)
state the rules. The status words are those of
[How to read this chapter](#how-to-read-this-chapter).

The evidence keeps four kinds of claim apart:

- The **oracle** states what an accepted transition average, model,
  calibration, dataset and comparison satisfies, about the kernel's
  definitions: the identities of the closed form, the value of
  `average_at`, the references of a model, the exact verdict, the recorded
  fingerprint, and that the declarations of `nature::model` and
  `nature::errorbar` change no `std` validity or value.
- The **bridge** states what an accepted transition average means in
  Mathlib: at a real point of its chart it is the sum of the squared
  entries of the eigenprojectors of the real symmetric field.
- **Tests** are evidence for the diagnostics, the codes, the wire, the
  generated code, the byte identity of the generated code without the model
  and its data, and native execution. They prove nothing for all inputs.
- **Assumed** are the physical readings of a model, which no theorem and no
  test can establish.

### Oracle theorems of physical models

All of these are Proved (oracle). Names are relative to `VastitasOracle`.

| Module | Theorems | Statement |
| --- | --- | --- |
| `SpectralAverage` | `checkAverage_sound`, `AverageValid.value_at`, `AverageValid.averageAt_on_chart`, `averageAt_off_chart`, `averageAt_eq`, `transitionAverage_sound`, `accepted_average_at`, `Examples.example_value` | An accepted transition average has a symmetric field and satisfies `AverageValid`, the structure of its checked identities: the rank and exponent limits, basis indices below the rank, canonical polynomials, a nonzero denominator, the reduction of the integrand by χ, N·g²ᵉ = D·T for the checked trace form T, and D·Q = gᵐ with m at most the total degree of D. At a rational point with g(p) ≠ 0, D(p) ≠ 0 and N(p)/D(p) = T(p)/g(p)²ᵉ, and `average_at` is that rational, never the failure pair; where g(p) = 0 it is `(0, 0)`, whatever the closed form. The runtime tests g(p) ≠ 0 before it evaluates D(p), and gives N(p)/D(p) exactly where both are nonzero. Every average of a valid environment is an average of a branch of a spectrum of a symmetric endomorphism on its object. An accepted call of `average_at` names a declared average: its declaration records the basis pair and the certificate, its field is declared `symmetric`, its spectral and gap certificates are valid, and the call evaluates to that value for that pair. For the field of the spectral observations, the average at (3, 4) is 8/25, decided by `decide +kernel` |
| `NatureModel` | `checkModel_sound`, `predictsAverage_sound`, `model_sound`, `checkModel_regime_free` | An accepted model names a `model` family at a declared smooth object X, an endomorphism on X whose free module has the prepared and the observed vector among its basis indices, a reading of X, a convention and a transition average on X from the prepared to the observed vector of a branch of a spectrum of the endomorphism; for every model of a valid environment the rows are symmetric and the average satisfies `AverageValid`. The check of a model does not read its regime |
| `NatureErrorbar` | `checkCalibration_sound`, `checkDataset_sound`, `gradient_exact`, `verdict?_sound`, `checkComparison_sound`, `checkComparison_verdict_unique`, `comparison_fingerprint`, `checkComparison_stale`, `comparison_sound` | An accepted calibration calibrates at least one coordinate, at distinct coordinates of its object, with positive uncertainties. An accepted dataset has a positive coverage factor, between 1 and `datasetPoints` points, a model and a calibration of its object, and every point with a positive uncertainty and, with the calibrated values, on the chart D(g) of the prediction. The derivative that the kernel computes is the derivative of N/D, as a quotient of dual numbers where D(p) ≠ 0. A computed verdict is `consistent` exactly when every point satisfies (A(p) − v)² ≤ k²·(u² + Σ_c (∂A/∂c)²·u_c²), and two accepted comparisons of one dataset under one calibration record one verdict. An accepted comparison records the fingerprint of the canonical content of its calibration, and one that records another fingerprint is rejected, whatever its verdict. For every comparison of a valid environment, A(p) = T(p)/g(p)²ᵉ at each point, with the certificate that the declaration of the predicted average records and the exponent of its branch |
| `NatureWeakening` | `model_errorbar_free`, `model_errorbar_free_of_valid`, `model_errorbar_weakening`, `average_model_free` | Conventions, models, calibrations, datasets, comparisons and their families, at any position of an environment with unique ids, change the validity of no entry that the nature checks do not check, transition averages included, for every class ranking, the validity of no binding, `average_at` included, and the value of no binding; appended at the end they need no hypothesis on ids. A transition average and `average_at` are as valid, with the same values, with and without them |
| `SpectralWeakening` | `average_weakening` | Transition averages at any position of an environment with unique ids change neither the validity nor the value of a binding that names none of them, and the validity of no entry that names no spectral declaration, for every table of class ranks. The weakening theorems of the spectral observations cover averages with their statements unchanged |

### Bridge theorem of the transition average

All of these are Proved (bridge). `lean-bridge/Audit.lean` requires each
name.

| Module | Theorems | Statement |
| --- | --- | --- |
| `Spectral` | `simple_spectrum_of_chart`, `average_eq_sum_eigenprojector`, `accepted_average_eq_sum_eigenprojector` | At a real point x of the chart, g(x) ≠ 0, the gap certificate makes Mathlib's eigenvalues of the real symmetric H(x) distinct. There D(x) ≠ 0 and N(x)/D(x) = T(x)/g(x)²ᵉ = Σₖ Pₖ[j, i]², where `eigenprojector` is the real vₖvₖᵀ of Mathlib's orthonormal `eigenvectorBasis`. For every average of a valid environment this holds at every real point of its chart |

### Hypotheses and gaps of the physical model proofs

- The premises of each theorem are those of its claim in the
  [specification](spec/nature-physical-model.md) and in
  [`spectral.transition-average`](spec/std-linalg-spectral.md#spectral.transition-average):
  a valid environment, an accepted check, a point of the chart, and for the
  bridge a real symmetric field at the point.
- The fingerprint is a 64-bit FNV-1a digest, which can collide. What is
  proved is that an accepted comparison records the current fingerprint of
  its calibration and that a comparison that records another one is
  rejected, not that every change of a calibration changes its fingerprint.
- That the rejection of a stale comparison has the code `E_STALE`, with the
  message that names the current fingerprint, is Tested.
- That the generated code is byte identical without the model and its data
  is Tested; the weakening theorems state validity and values.
- The weakening theorems state the validity of each entry for every fixed
  table of class ranks, and `EnvironmentWeakening` states the validity of the
  whole environment. That the kernel accepts a whole program without its
  `nature` declarations is Tested (`tests/two_level.lean`).
- No theorem composes `accepted_average_at`, whose value is a rational, with
  the real sum of the bridge. `accepted_average_at` gives the declared pair
  and the spectral, gap and closed-form certificates that the bridge takes;
  the step from the rational point and value of the observation to their
  real casts, and the reading of the declared symmetric rows as a Hermitian
  matrix at that point, are not proved.

### Assumed in physical models

These readings are Assumed. A program records them, and no check, theorem
or test establishes them:

- that the declared field, preparation, observable and regime describe the
  experiment, the rotating-wave approximation of the example included;
- that the transition average is the long-time average of the transition
  probability under the dynamics of the field;
- that the uncertainty of a calibration propagates to first order, through
  the exact derivative of the prediction;
- that the uncertainties of the points and of the calibration are
  uncorrelated.

The fingerprint detects a changed calibration. It is a 64-bit FNV-1a
digest, not a cryptographic commitment, and it authenticates nothing.

### Physical models: tested, not proved

- The checks of averages, models, calibrations, datasets and comparisons,
  with their diagnostics: the kernel regressions `AverageRegression`,
  `NatureModelRegression` and `ModelDeclarationRegression`,
  `tests/physical_models.lean`, `tests/two_level.lean` and the six rejected
  packages `examples/reject/packages/two-level-*`.
- The wire: no certificate or trace is on the wire, and a forged closed form, verdict, fingerprint, prepared vector,
  coverage factor or recorded text is rejected: the same tests.
- Staleness end to end: a changed calibration is `E_STALE` naming the
  current fingerprint, the program without its comparison and without every
  `nature` declaration generates byte-identical code, and the comparison
  recorded again is accepted (`tests/two_level.lean`).
- That the producer of a certificate finds the trace form and the unit
  certificate for every accepted average. Soundness does not depend on it:
  the kernel checks every certificate.
- The generated code of `average_at` (`tests/emit_golden.lean`), the native
  fixture `spectral_average_programs` of `scripts/check_indexed_native.sh`,
  and native execution of the acceptance program and its mutations.
- The limits `datasetPoints` and `recordTextBytes`, in the frontend and in
  the kernel, and the rational literals of the values: on the wire a value
  that is no literal, such as a tower of powers, is `E_PROTOCOL` before
  anything is computed (`ModelDeclarationRegression`,
  `tests/physical_models.lean`).

## Gluing two charts

**Components of the current route.** The theorems of this section are about
the checks of the gluing declarations, which the routes use. No theorem of
this section takes the `CheckedInput` of an entry point. The bridge theorems
read the kernel's definitions of the checks.

`GluingDeclarations.lean` holds the actions of the checks: the chart
transition with its inverse (`checkTransition`) and its structure maps
(`checkOverBase`), the identity of a cover (`checkCover`), the witness of a
separation or a manifold claim (`checkSeparation`), and the charts and the
overlap of a projective claim (`checkProjectiveChart`,
`checkProjectiveOverlap`). `GluingValidity.lean` reads the opens of each site
(`openData?`, `chartData?`, `open?`) and holds the checks of the
declarations (`checkSmoothOpen`, `checkGlued`, `checkCover`,
`checkSeparated`, `checkManifold`, `checkProjective`), which `Entry.Valid`
of `IndexedValidity.lean` calls. `IndexedGluingSource.lean` elaborates the
declarations and gives the diagnostics with the same actions. The
[acceptance map](stage7-acceptance.md) links each acceptance condition to
the evidence below, and [Gluing declarations](language/gluing.md) states
the rules. The status words are those of
[How to read this chapter](#how-to-read-this-chapter).

The evidence keeps four kinds of claim apart:

- The **oracle** states what an accepted glued object, cover and claim
  satisfies, about the kernel's polynomials: the relations and both
  composites of a chart transition, the identity of a cover, the identity of
  a witness, the chart and overlap identities of a projective claim, and the
  site of every open that a check reads. It also states that gluing
  declarations change no value of a primitive, and that declarations of
  other kinds change no check of a gluing declaration.
- The **bridge** states what an accepted cover and an accepted separation
  witness mean in Mathlib: an ideal that is the whole ring, and a ring map
  that is onto.
- **Tests** are evidence for the diagnostics, the codes, the wire, the byte
  identity of the generated code without the gluing declarations, and native
  execution. They prove nothing for all inputs.
- **Planned** are the glued scheme in Mathlib, its separatedness, its
  isomorphism with the projective line, and the real projective line as a
  smooth manifold. No theorem states them.

### Oracle theorems of gluing

All of these are Proved (oracle). Names are relative to `VastitasOracle`.

| Module | Theorems | Statement |
| --- | --- | --- |
| `Gluing` | `checkIdentity_ok`, `checkTransition_sound`, `checkCover_sound`, `checkSeparation_sound`, `checkProjectiveChart_sound`, `checkProjectiveOverlap_sound` | An accepted action establishes its identities between kernel polynomials. A chart transition and its inverse have one image for each coordinate of their targets, in normal form; each sends every element of the basis of the other open to an exact combination of the basis of its own; and both composites have the images of the identity (`TransitionValid`). A cover has one coefficient for each open, at least one open, and $\sum_i a_i f_i - 1$ is an exact combination of the basis of its object. A witness has the normal form of the inverse coordinate of the first open after the substitution of the inclusion and the transition, and it is a polynomial in the coordinates of the two charts. A projective chart and its inverse compose to the identity both ways, the inverse respects the relations of the chart, and the open of the chart has the normal form of its image (`ChartValid`). The two entries of a projective claim dehomogenize at different coordinates, and $s_1 \cdot \varphi^{\#}(t_2) - t_1 \cdot \varphi^{\#}(s_2)$ is an exact combination of the basis of the first open |
| `Gluing` | `openData_zariski`, `openData_smooth`, `chartData_zariski`, `chartData_smooth`, `open_some`, `open_zariski`, `open_smooth`, `glued_site` | An open of the Zariski site is a declared principal open of a presented object, both of the implementation of the gluing, and an open of the smooth site is a declared smooth open of a smooth object of that implementation, whose presentation is the free presentation of its coordinates. The opens of an accepted gluing are opens of the site of its implementation. No check reads an open of the other site |
| `Gluing` | `glued_sound`, `cover_sound`, `separated_sound`, `manifold_sound`, `projective_sound` | An accepted glued object has two opens of different charts in the site of its implementation and a chart transition that satisfies `TransitionValid`. An accepted cover has distinct opens of its object in the site of the object and the identity of `checkCover_sound`. An accepted separation claim names a glued object of the Zariski site, and an accepted manifold claim one of the smooth site whose charts have the stated dimension; both satisfy the identity of the witness. An accepted projective claim has two distinct homogeneous coordinates, names a glued object of the Zariski site, gives one entry for each chart in the order of the opens, each satisfying `ChartValid`, and dehomogenizes at different coordinates |
| `GluingWeakening` | `evalPrimitive_gluing_free`, `views_gluing_free`, `checkSmoothOpen_append`, `checkGlued_append`, `checkCover_append`, `checkSeparated_append`, `checkManifold_append`, `checkProjective_append` | Gluing declarations added to an environment change the value of no primitive, and they leave the presented objects, the smooth objects and the markers of the implementations that every other check reads unchanged. Declarations that no gluing check reads, such as metrics, frames, physical dimensions, spectral and physical-model declarations, change no check of a gluing declaration; the weakening theorems of the frames, the physical models and the spectral observations cover the gluing declarations with them |
| `GluingWeakening` | `entryValid_gluing_insertion`, `validEntry_gluing_insertion`, `validPrimitiveBinding_gluing_insertion`, `primitiveBindingValid_gluing_insertion`, `entryValid_gluing_insertion_of_valid`, `validPrimitiveBinding_gluing_insertion_of_valid`, `flat_sharp_gluing_free`, `entryValid_gluing_weakening`, `validEntry_gluing_weakening`, `validPrimitiveBinding_gluing_weakening` | Gluing declarations, valid or not, at any position of an environment with unique ids change the validity of no declaration that is not a gluing declaration, for every table of class ranks, and the validity of no binding, `flat` and `sharp` included; at the end of an environment the same holds with no hypothesis on ids |

### Bridge theorems of gluing

These are Proved (bridge). `lean-bridge/Audit.lean` requires each name.

| Module | Theorems | Statement |
| --- | --- | --- |
| `AlgebraicGeometry.Kernel.Gluing` | `cover_sum_eq_one`, `cover_span_eq_top` | For an accepted cover, $\sum_i a_i f_i = 1$ in the presented algebra `Presented x` of its object, and the classes of the polynomials of its opens span the unit ideal |
| `AlgebraicGeometry.Kernel.Gluing` | `separation_surjective` | For an accepted separation witness, the algebra map `tensorHom`, from the polynomial ring in the coordinates of both charts to the presented algebra of the first open, which sends the coordinates of the first chart to themselves and those of the second to their images under the chart transition, is surjective |

### Hypotheses and gaps of the gluing proofs

- The premises of each theorem are an accepted check, or an accepted action
  with its budget. The theorems state identities of kernel polynomials, and
  the bridge reads them in Mathlib.
- The weakening theorems do not say that gluing declarations leave one
  another unchanged: a cover names its opens, and a claim names its glued
  object. That the program of `tests/gluing.lean` without its gluing
  declarations is accepted and generates the same code, byte for byte, is
  Tested.
- `environment_gluing_insertion` states the validity of a whole environment
  whose other declarations are no gluing declarations.
- No theorem constructs the scheme glued from the charts in Mathlib, states
  that an accepted separation claim makes it separated, that an accepted
  projective claim makes it isomorphic to $\operatorname{Proj} \mathbb{Q}[s, t]$,
  or that an accepted manifold claim makes the glued real points a smooth
  manifold with a closed graph of the chart transition. These are Planned.
  The bridge states nothing about the smooth site: the Hausdorff meaning of
  a manifold claim is the argument of
  [Manifold claims](language/gluing.md#manifold-claims), with no Mathlib
  proof.
- A manifold claim is sufficient, not necessary. That a Hausdorff gluing
  without a polynomial witness is rejected is incompleteness, not a wrong
  acceptance, and no theorem states which gluings have a witness.

### Gluing: tested, not proved

- The checks of smooth opens, glued objects, covers and claims, with their
  diagnostics: the kernel regression `GluingRegression`, `tests/gluing.lean`
  and the eight rejected packages `examples/reject/packages/gluing-*`.
- The wire: each form serializes to its record, and a forged image, open,
  implementation, witness, dimension, coefficient or homogeneous coordinate
  is `E_GLUE`, and an unknown field `E_PROTOCOL`
  (`forged_stage7_records_are_rejected_by_the_kernel`).
- No runtime footprint: the kernel emits the same code, byte for byte, with
  and without the gluing declarations
  (`stage7_declarations_leave_the_generated_code_unchanged`), and a function
  body that names a gluing declaration is `E_TYPE`
  (`a_stage7_declaration_is_not_a_value`).
- Native execution of the acceptance program
  `examples/packages/geometry/projective-line/`. At run time it composes Stage 2
  morphisms over a base that have the same images as the chart transition
  of the projective line. No check ties those morphisms to the gluing, and a
  gluing declaration has no runtime value, so the run is evidence for those
  morphisms and for the absence of a runtime footprint, not for the gluing.

## History

This section holds the issue references of the chapter, by the section that
each comes from.

- **Proof oracle and axiom audit.** The section of ADR 0001 on mathematical
  alignment is its amendment for
  [#285](https://github.com/MGYamada/Vastitas/issues/285). The first increment of that issue replaced the two
  direct Mathlib imports of the oracle with the core lemmas that the section
  names, and it removed the transitive Batteries import of `ModuleEffects`.
  It removed no proof and no theorem. It added neither `VastitasMath` nor
  `VastitasBridge`, and it claimed no std correspondence and no
  constitutional theorem that did not exist before it. The entry of
  `Main.readBounded`, the bounded stdin reader of the kernel process, carried
  the reference [#580](https://github.com/MGYamada/Vastitas/issues/580). The
  `KernelDecode` evaluator and its derived `ToExpr` functions came with
  [#1039](https://github.com/MGYamada/Vastitas/issues/1039).
- **Public verification modes.** The split of the proof by function came
  with [#1061](https://github.com/MGYamada/Vastitas/issues/1061). The bound
  on the size of one function is
  [#1068](https://github.com/MGYamada/Vastitas/issues/1068), and the bound
  that the checkers' replay sets on a program is
  [#1069](https://github.com/MGYamada/Vastitas/issues/1069).
- **Independent internal Lean export audit.** Until
  [#539](https://github.com/MGYamada/Vastitas/issues/539), Vastitas compiled a vendored copy of nanoda_lib 0.4.31.
  Since that change it neither bundles nor builds a checker. The Planned
  Official mode is [#282](https://github.com/MGYamada/Vastitas/issues/282). For the binding of an exported theorem
  to the accepted source/Core and the generated artifact, see
  [#159](https://github.com/MGYamada/Vastitas/issues/159) and [#184](https://github.com/MGYamada/Vastitas/issues/184) and the release gate #282.
- **Storage and resource programs.** The index equations of the storage
  audit prove no global compiler work bound.
  [#422](https://github.com/MGYamada/Vastitas/issues/422), which reported the
  cost of that audit, is closed. The resource work budget bounds resource
  checking.
- **Exact geometric references.** The title of the
  polynomial symplectic reference carried the reference [#211](https://github.com/MGYamada/Vastitas/issues/211).
  The title of the rational SOS cover reference carried
  [#244](https://github.com/MGYamada/Vastitas/issues/244) and [#237](https://github.com/MGYamada/Vastitas/issues/237), and the reference completes
  neither issue.
- **Geometry standard-library migration regressions.** The separate proofs
  and actual-source regressions fulfill #49 and #58–63, as
  [the migration map](internals/indexed-checker.md#finite-geometry-migration-acceptance)
  records. The migration removed the temporary `stdlib/indexed` facade.
- **Exact affine algebra checker.** The tracker of Stage 2's finite
  affine-geometry profile is [#571](https://github.com/MGYamada/Vastitas/issues/571). The transition
  `D(x) ≅ D(y)` that `AffineOpenRegression` covers is the transition of
  [#104](https://github.com/MGYamada/Vastitas/issues/104). `pullbackHom_compose` and `specMap_compose` carry the
  reference [#362](https://github.com/MGYamada/Vastitas/issues/362).
- **Frames and physical dimensions.** The tracker of Stage 4's finite profile
  of frames, change of frame and physical dimensions is
  [#759](https://github.com/MGYamada/Vastitas/issues/759). The finite basis
  adequacy of [#518](https://github.com/MGYamada/Vastitas/issues/518), the
  Gram transport of [#264](https://github.com/MGYamada/Vastitas/issues/264)
  and the minimal `nature::dimension` of
  [#300](https://github.com/MGYamada/Vastitas/issues/300) are the parts of
  those issues that the section's theorems cover. The weakening of whole
  environments, with the class ranks, is
  [#770](https://github.com/MGYamada/Vastitas/issues/770).
- **Spectral observations.** The tracker of Stage 5's finite profile of
  exact spectral observations is
  [#806](https://github.com/MGYamada/Vastitas/issues/806). Its bridge
  integration step added `Spectral/Accepted.lean`: the emitted reverse Core
  of an accepted trace power as the Daleckii–Krein cotangent, the gradient
  at every real point and the implicit-function form of an accepted branch
  differential. The exact spectral pair of
  [#337](https://github.com/MGYamada/Vastitas/issues/337), the finite charts
  of [#765](https://github.com/MGYamada/Vastitas/issues/765) and steps 1 and
  2 of [#471](https://github.com/MGYamada/Vastitas/issues/471) are the parts
  of those issues that the section's theorems cover.
- **Physical models.** The tracker of Stage 6's finite profile of one
  physical model is [#841](https://github.com/MGYamada/Vastitas/issues/841).
  The step from the rational value of an accepted `average_at` to the real
  sum of the bridge, which
  [Hypotheses and gaps of the physical model proofs](#hypotheses-and-gaps-of-the-physical-model-proofs)
  names, is [#856](https://github.com/MGYamada/Vastitas/issues/856).
- **Gluing two charts.** The tracker of Stage 7's finite profile of gluing
  two charts is [#878](https://github.com/MGYamada/Vastitas/issues/878), and
  the Fast like C rule that its acceptance map follows is
  [#877](https://github.com/MGYamada/Vastitas/issues/877). The glued scheme
  and its separatedness in Mathlib, the isomorphism with the projective line,
  the closed graph and the Hausdorff property of a manifold claim and the
  real projective line as a smooth manifold are
  [#879](https://github.com/MGYamada/Vastitas/issues/879). The proof that
  gluing declarations change the validity of no other declaration was
  [#883](https://github.com/MGYamada/Vastitas/issues/883). A standard
  library module of the projective line and the real projective line is
  [#882](https://github.com/MGYamada/Vastitas/issues/882). Three or more
  charts with their cocycles are
  [#151](https://github.com/MGYamada/Vastitas/issues/151), the gluing of
  sections [#98](https://github.com/MGYamada/Vastitas/issues/98), smooth
  covers without a unit-ideal witness
  [#237](https://github.com/MGYamada/Vastitas/issues/237), and the transfer
  theorems between the sites
  [#606](https://github.com/MGYamada/Vastitas/issues/606).

- **The public checker route.** The cutover to the single wire schema epoch
  of [#533](https://github.com/MGYamada/Vastitas/issues/533) retired the
  routes of protocols 2 to 7 with their theorems: the oracle modules
  `LegacySource` and `IndexedWire`, `CallCoverage.legacy_wire` and
  `indexed_wire`, `IndexedReverseCore.compiled_codegen_input`,
  `public_compiled_entries`, `public_compiled_main_total` and
  `legacy_compiled_codegen_input`, `SmoothReverseCompiled.public_wire_entries`
  and `legacy_wire_entries`, and the bridge theorems
  `public_wire_entries_frechet` and `legacy_wire_entries_frechet`.
  `GeometryCompatibility.compiler_uses_checked_profile`, `wire_profile` and
  `GeometryResults.wire_dimension_result` took the `CheckedInput` of protocol
  7 before and take that of `ResourceSource.Wire.check` since. The sections
  "Current public checker routes", "Public acceptance of protocol 7" and
  "Legacy translation and public acceptance of protocols 2 to 6" became
  [The public checker route](#the-public-checker-route) and
  [Legacy translation](#legacy-translation), and "Edit authority acceptance
  (protocol 6)" became [Edit authority acceptance](#edit-authority-acceptance).
- **Oracle theorems.** The sorted check `Namespace.distinctIds` of declaration
  IDs replaced a comparison of every pair in
  [#1037](https://github.com/MGYamada/Vastitas/issues/1037).

The rewrite of the book ([#605](https://github.com/MGYamada/Vastitas/issues/605)) retitled these sections and
kept their former anchors:

- "Internal indexed declaration foundation" is
  [Indexed declarations, bodies and public acceptance](#indexed-declarations-bodies-and-public-acceptance).
- "Exact affine algebra checker (Stage 2, #571)" is
  [Exact affine algebra checker](#exact-affine-algebra-checker).
- "Presented affine declarations (internal, Stage 2 S2)" is
  [Presented affine declarations](#presented-affine-declarations).
- "Morphisms over a base (Stage 2 S4)" is
  [Morphisms over a base](#morphisms-over-a-base).
- "Fiber products and Cartesian evidence (Stage 2 S5)" is
  [Fiber products and Cartesian evidence](#fiber-products-and-cartesian-evidence).
- "Principal opens and restriction (Stage 2 S6)" is
  [Principal opens and restriction](#principal-opens-and-restriction).
- "Polynomial symplectic reference (#211)" is
  [Polynomial symplectic reference](#polynomial-symplectic-reference), and
  "Rational SOS cover reference (#244 / #237)" is
  [Rational SOS cover reference](#rational-sos-cover-reference).
