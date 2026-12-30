# Checking pipeline

This chapter describes how the compiler checks generics, abstract types and
function values: how it enumerates dispatch keys, specializes function values
and audits the Core that code generation receives. The rules themselves are in
[Generics and dispatch](../stage1a.md) and [Function values](../stage1b.md).
[Verification boundaries](../verification.md) states which of these checks are
proved.

## The public path

The wire protocol carries surface types, lambda expressions and expression
invocation. `ResourceSource.Wire.typeCheck` decodes that unresolved syntax
after any [token replay](../protocol.md#token-bearing-modules). It calls
`Wire.checkDecoded` once with the entry rule for this request. This passes
the pure program to the common `Indexed.AuthoritySource` composition.
Its `Indexed.FunctionSource` compiler lowers functions into independently
audited indexed Core, including programs without Fn constructs.

`SourceTyping.lean` supplies the operand inference order, scalar operator
rules and pair element rule for both indexed and token-bearing bodies.
For example, each operand of integer division determines its own type.
Only a floating-point width can pass from the result to the operands of
a division. Each argument of `pair` also determines its own type. The
elaborators supply scope lookup, literal recognition and the operations
of their respective representations. Stream access, borrowing and
`NativeFast` still require their own checks.

The old Raw/Checked Core and its checker `checkModule` remain retained internal
APIs; Main does not call them. Their older source-correspondence results do not
imply correspondence for the current source lowering.

## Dispatch checking

For a generic with `n` parameters, the kernel enumerates every key in
`{Nat, Int, Bool, Unit}^n`, at most 4096 keys, checks every key for ambiguity
and checks that every key of the callable domain has a winner.
[Selection](../stage1a.md#selection) gives the rules. A diagnostic for an
ambiguous key shows the normalized signatures, the components that conflict
and, when one exists, a signature that resolves the key. Such a hint addresses
the reported key only; the edited family must still pass every check.

The kernel specializes and type-checks every method body for every key at
which the method applies, so an invalid broad method cannot hide behind more
specific ones. Selected calls become ordinary calls of the checked Core. The
kernel rejects recursion after specialization, including cycles through
ordinary functions; a call from one specialization to another is valid when
the resulting dependency graph has no cycle.

## Abstract types and contracts

Abstract types, `subtype` declarations and abstract methods are records of a
module of the request
([Finite abstract declarations](../protocol.md#finite-abstract-declarations)).
The frontend retains unresolved paths and spans; the kernel independently resolves names, audits edit
authority, constructs the hierarchy, and selects executable methods. The
backend creates the indexes and hierarchy; the wire cannot supply trusted
owners, capabilities, resolved targets or selected winners.

`VastitasOracle.AbstractTypes` imports the actual hierarchy implementation.
It exposes its retained validation evidence (hierarchy validity, built-in
relations, concrete values and capability facts), proves the actual hierarchy
construction invariant under permutations of type and membership declarations,
and connects selected targets to the existing finite engine's nominal
optimality theorem. Namespace membership authority is independently audited.
The existing checked-core typing, dependency and termination theorems continue
to concern the exact returned core. Source-to-IR preservation, filesystem
identity authenticity and native toolchain equivalence remain outside the proof
boundary. Ordinary compilation and generated executables require no mathlib.

Package inputs also audit every scalar-to-abstract relation in the transitive
closure. The ancestor's exact module must have declared a membership for that
scalar into the ancestor or one of its descendants. Support paths use abstract
inheritance alone, so scalar membership cannot circularly justify itself.
Foreign inheritance and aliases remain legal when they reuse independently
owner-authorized scalars; introducing another foreign membership reports `E_OWNER`.
The audit reconstructs origins from decoded package/module declarations.

## Function specialization

No function value survives into the generated program. A definition that
returns a function value becomes a definition with a `Unit` result in the
internal Core, and the compiler carries its static result target separately.

Lean independently checks lambda free names, assigns lambda IDs by syntax
traversal, validates signatures, and constructs every applicable dispatch
specialization. Whole-key ambiguity, explicit-domain coverage, nonwinning
methods, out-of-domain applicable bodies, and the 4096-key bound remain intact.

All definitions, including unused higher-order functions and lambdas, undergo
a signature-probe checking pass. Abstract function parameters can supply typed
probe results only in this pass; arguments and erased computations are still
checked. The resulting audit module is passed through the core checker.
A separate pass with fresh state specializes executable calls by definition ID
and function-argument IDs. Audit probes never enter that pass or native output.
Each function instance has its own 4096-unit body-checking budget. A bounded
worklist suspends calls until their specialized callee is available, including
calls returning Fn values; the caller's body budget is retained on resumption.
Call-chain length, declaration order, and an unrelated lambda do not share or
reduce that budget. Completed instances are memoized and active cycles rejected.

All-probe audit requests reuse a body by source definition and the complete
equality pattern of its Fn arguments, after checking each exact formal
signature. For example, `(p, p)` and `(p, q)` have distinct templates. Returned
input probes are renamed back to the actual caller argument; a template-local
probe receives a fresh caller-side name, retained for repeated identical
requests. Concrete and mixed probe/concrete calls keep their original keys.
Non-input probe results are abstract signature witnesses; reuse does not infer
that results of different wrapper calls denote the same function. Executable
specialization independently reconstructs their concrete targets, including
factories returning Fn values through long forwarding chains.
The independent audit checks the positional bijection, signatures, emitted
origin and return renaming. A 90-function forwarding chain does not spend
4095 instances rechecking fresh names: its audit has one probe template and
one concrete instance per wrapper, plus the ordinary entry and scalar callback.
This also applies when wrappers return Fn values. The normalization and
independent alias check are quadratic in Fn parameter arity; the regression
establishes linear instance counts for forwarding chains, not a general linear
compiler bound or achieved native performance.

Each pass permits at most 4096 specialized instances in a compilation unit.
Every lambda instance counts, as does every instance of a higher-order function;
plain first-order named functions do not consume that budget. Limits report `E_LIMIT`.
Recursive specialization is rejected, followed by the core dependency audit.

The common indexed function compiler also has a **1,000,000-unit aggregate
elaboration budget** per pass. `IndexedFunctionWork` counts each expression,
statement, block and function header once, plus parameter slots and unpacked
binding slots. Both branches, nested lambda bodies and all call arguments count.
These units are an admission policy, not elapsed time, allocation bytes, or
native instructions. Type syntax and namespace traversal have separate limits.

Before lifting/preparation, work is summed across ordinary functions, every
applicable method/key, unapplied contributions and extra pure fragments. Method
expansion also charges before retaining each instance, so separate families
cannot each spend a fresh budget. Nonwinning and out-of-domain instances count.
The actual audit and executable passes independently charge every compiled
Fn specialization before checking its body; an already cached instance is not
charged twice. Each pass additionally caps worklist requests at the smaller of
a structural bound and 2,000,001, which is two requests per unit of the
elaboration budget plus one final completion step. The passes retain separate
counters and target states.

Exceeding any budget rejects the entire input with `E_LIMIT`; it never licenses
omitting an unused body or accepting a partial dispatch audit. The exact returned
pass carries its accumulated work and independently checks the upper bound.
Every request uses this common pure-function path, including pure resource
fragments. This does not bound resource-plan expansion/replay, all namespace
resolution, quadratic local-context operations, or total compiler wall time.
Separate budgets bound two of these:
[Resource checking work](../storage/checked-storage.md#storage-functions--resource-checking-work)
bounds resource checking, and the limits of
[Package namespaces](../protocol.md#package-namespaces) bound namespace
work. The [History](#history) section names the issues that reported these
limits. Existing per-body, dispatch-key and higher-order-instance limits remain
in force.

An independent structural predicate checks the recorded static target and
erased function-argument signatures against backend definitions. The actual
returned core then passes the existing whole-module typing and dependency
audits. Only after those checks does code generation retain functions reachable
from the validated `main` entry point. Unused bodies cannot escape checking by
being absent from generated code.

The oracle proves capture freedom, static signature consistency, and typing,
dependency order and termination of the exact returned core through the actual
public acceptance path. Full operational correspondence from surface lambda
syntax through specialization, parser and JSON correctness and native code equivalence
remain outside these proofs. See [verification boundaries](../verification.md).

### Internal identities and resource limits

`Indexed.FunctionSource` uses its own checked definition/origin and
specialization keys: its targets (`Compiler.TargetName`) distinguish executable
definitions from signature probes, and a specialization `Key` stores a
definition and its ordered function-argument targets. The audit and executable
passes keep separate state; see [indexed acceptance](../verification.md).
These targets and keys change no public JSON name.

Resource values are defined in
[`lean-kernel/compiler-limits.json`](https://github.com/MGYamada/Vastitas/blob/main/lean-kernel/compiler-limits.json).
The frontend reads it in `cli/Frontend/Syntax.lean`. The kernel reifies the values
as transparent natural-number definitions in `VastitasKernel.Limits`. Lake
tracks changes to the file for both. Parsing depth, source traversal, body checking,
generated lets, aggregate elaboration work, specialization count, dispatch keys, dispatch-table
work, authority-trace work and namespace resolution
retain separate named budgets even when their numeric values coincide.

## Pairs in Core

The actual core carries finite Pair types and primitive operations. Native code
uses Lean `Prod Nat Nat` or `Prod Int Int`. Current indexed typing, evaluation and
termination proofs include these cases. The old raw-Core source-correspondence
theorems cover Pair only in the retained pipeline. Neither set establishes
general tuples or source-function rewriting correspondence.

## Regression coverage

The [contract example](https://github.com/MGYamada/Vastitas/blob/main/examples/book/abstract/abstract-contracts.vast) checks, builds and
runs to 42. `tests/abstract_contracts.lean` exercises the
actual checker, native flat/package/--lib paths, higher-order lowering, unions,
empty domains, overlapping/conflicting results, authority and tampered IR.

`tests/functions.lean` checks native calls, aliases, parameters/results, nested
Fn contracts and lambdas, zero/Unit/multiple arguments, dispatch, multiple
explicit libraries, captures, invalid unused bodies, mismatched types/arity,
runtime target choices, recursion, the 4096-instance boundary and forged IR.
`VastitasPublicTest.IndexedWireRegression` checks JSON acceptance and rejection
through the public checker directly; `IndexedFunctionRegression` covers the common function
compiler and forged static ledgers. The current function compiler additionally
reconstructs caller/target occurrence counts from the returned Core and checks
them against its emitted-call ledger. Generic-call records retain the emitted
target ID and caller specialization and must cover all actual generic calls,
including repeated calls and both branches. These audits apply separately to
the signature and executable passes; they are not source operational or native
refinement proofs. Both macOS and Linux CI run these
with no oracle/mathlib checkout; a separate job builds and audits the proofs.

The indexed audit also checks duplicate identities with different signatures
against the original existential predicate, including witnesses at every
position. Declaration-order/shared-callee cases pin the emitted dependency
order, while the existing 60-second watchdog covers 20,000 functions with and
without a lambda, reversed declarations, and a shared callee.

`tests/pairs.lean` checks Pair source/raw-IR typing and native execution in both
input modes, with mutations of the request; `IndexedCoreRegression` audits
indexed Pair terms. `PairRegression` retains old-Core construction, projection, call and
code-generation audit tests.

## Promotion proofs and fixture

The specification [std::arithmetic::generic](../spec/std-arithmetic-generic.md)
states the contract of promotion, and [Promotion](../stage1a.md#promotion)
describes it. `tests/promotion.lean::stdlib_ir_matches_proof_fixture` runs
`vastitas check` on an empty input file with the three canonical stdlib files
as `--lib` inputs and captures the request that the driver writes. It
compares the complete JSON against `tests/fixtures/promotion.json`; it does
not substitute a handwritten AST. Both no-mathlib CI jobs run this test.

`VastitasPromotion.IndexedFixture` runs `ResourceSource.Wire.check json false`,
the public path used by Main, on `promotion.json` while elaborating the
fixture. It reflects the returned `pureProgram.executable.core.module` as
ordinary transparent Lean data. Build-time checks compare that module with a
fresh public-checker result and independently check its indexed Core
typing/dependency audits. Lake tracks the JSON file as an input dependency
of this separate test/proof library; it is no dependency of ordinary
compiler builds. Concrete fixture acceptance and this
reflection agreement are executable checks, not a general decoder proof.
The reflection runs the checker and `reprStr` at elaboration time, so the
agreement rests on compiled evaluation that the axiom audit cannot see.

`VastitasOracle.IndexedPromotion` proves `IndexedEvaluation.Evaluates` on those
exact indexed Core bodies for arbitrary Nat/Int arguments. This states an equation
for the actual `Indexed.Core.Semantics.eval` at every sufficiently large bound.
Function selection in this fixed fixture uses the source name and actual input
scalar types; an expected result does not select a method. The proofs include
the actual argument/temporary lets, scope/ascription wrappers and helper calls:

| Theorem | Contract |
| --- | --- |
| `promotion_total` | Each of the four bodies evaluates to the specified Pair and has its exact concrete return type |
| `promotion_preserves_values` | Each evaluated component has its original integer value, interpreting Nat with `Int.ofNat` |
| `same_type_identity_nat`, `same_type_identity_int` | Same-type promotion preserves type, values and component order |
| `reversal` | Swapping inputs preserves common type and swaps components; the reversed actual body evaluates accordingly |
| `idempotence` | Re-promoting the resulting components preserves type and values |
| `embedding_preserves_addition`, `embedding_preserves_order`, `embedding_preserves_maximum` | The Nat-to-Int embedding preserves the required arithmetic/order facts |
| `addition_correct`, `maximum_correct` | The actual mixed bodies evaluate through their shared let, promotion call, projections and homogeneous kernel to the specified numerical result |

The individual `promote_nn/ni/in/ii`, `add_nn/ni/in/ii` and
`maximum_nn/ni/in/ii` lemmas expose the actual evaluation derivations. The
general current `IndexedProgramSafety` and `ResourceSource` acceptance theorems
provide the separate indexed typing/order/termination chain.
Idempotence does not replace the dependency-order proof.

This does not prove parsing, general JSON decoding, filesystem authenticity,
full surface/namespace rewriting equivalence, or native-toolchain equivalence.
Package source parity, namespace acceptance and flat/package native behavior
are covered by regression checks; the numerical fixture uses flat input.

### Regression and maintenance

`VastitasPromotion.IndexedRegression` enters the public JSON checker with the
fixture and with mutations of it. It checks all three returned finite
families, the 16 binary keys and selected method identities, exact Core
numerical results, executable entry/code generation and rejected forged
Core/source metadata. It uses the existing bounded indexed evaluator as test
infrastructure; the oracle proofs above establish arbitrary-input contracts.

Two mutations are accepted by ordinary typing but rejected by the
stdlib contract: a mixed method returning `pair(0, 0)` and a Nat/Nat method
returning `Pair<Int>`. The compiler has no special policy keyed on `promote`.
The native and raw-IR suites additionally cover large integers, zero, negatives,
invalid Pair forms, expected-type mismatch, ambiguity outside the domain,
coverage, nonwinners, cycles, ownership, aliases and function boundaries.

After an intentional stdlib change, regenerate and review the fixture:

```sh
VASTITAS_UPDATE_PROMOTION_FIXTURE=1 lake test -- --file promotion stdlib_ir_matches_proof_fixture
lake -d lean-kernel build VastitasPromotion.IndexedRegression
lake -d lean build VastitasOracle
```

A semantic change may require further proofs; regeneration alone is not approval
of a changed numerical policy. Run the full validation documented in
[verification](../verification.md), including hosted axiom and no-mathlib checks.
No `sorry`, `admit`, native-decision axiom or custom unproved axiom is used by
these numerical proofs.

The stdlib has one tracked set of definitions. Run
`python3 scripts/build_stdlib_package.py` to create the ignored manifest-mode
sources under `stdlib/target/package/`; `--check` verifies freshness. The
manifest location and logical module owners are unchanged.

## History

- Finite dispatch and abstract contracts are the initial increment of
  [#48](https://github.com/MGYamada/Vastitas/issues/48), not the complete
  historical Stage 1 design. Shared type variables and relational
  capabilities remain design work in
  [#37](https://github.com/MGYamada/Vastitas/issues/37).
- Function values were tracked in
  [#50](https://github.com/MGYamada/Vastitas/issues/50), and promotion
  completed the initial scope of [#55](https://github.com/MGYamada/Vastitas/issues/55).
  The standard-library sources were consolidated by #72–#76.
- The work that the elaboration budget does not bound, and its indexing
  costs, were reported in [#422](https://github.com/MGYamada/Vastitas/issues/422),
  [#423](https://github.com/MGYamada/Vastitas/issues/423) and
  [#426](https://github.com/MGYamada/Vastitas/issues/426). The three issues
  are closed: the resource work budget bounds resource checking, and the
  import and namespace budgets bound namespace work.
