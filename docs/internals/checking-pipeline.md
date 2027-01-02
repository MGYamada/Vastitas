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

### Macro calls in ordinary functions

A function that the ordinary checker reads can hold a
[macro call](../language/macros-and-io.md#macro-calls-in-ordinary-functions).
The source expression has two forms for it (`IndexedFunctionSource.lean`).
`macroCall` has the path and the place of the call, and the decoder makes it
from a node `macro` of a request. `expansion` has the tree of the expansion
too, and the decoder makes it from a node with the field `value` alone.
`typeCheck` refuses a request with such a field before it reads anything
else (`holdsExpansion` of `Effects/Wire.lean`). The search visits each array
and each object of the request once. It has no bound on the depth, and the
number of the bytes of a request bounds its steps.

`surfaceWith` of `Effects/Wire.lean` chooses the checker of each function
of a token-bearing module. A function with a call that the token replay can
read leaves the table (`ordinaryOnly`). For each other function with a call,
`invocationAt` finds the call in the tokens of the file: the path, the `!`
and the two parentheses are the tokens at the place of the node, and the
place ends at the closing parenthesis. `Expand.call` of
`Effects/Expand.lean` expands the call with the functions of the token
replay. `invocation` selects the declaration and marks the tokens of the
quote, the parser of the token replay reads the expansion, and `unfold`
expands the calls inside it. The marks and the work go from one call to the
next over all functions of the request, with the bound
`Limits.elaborationWork`.

`Effects/Ordinary.lean` turns the expression of that parser into a tree of
the ordinary wire (`expansion`). A token without a mark is a token of an
argument, and it keeps its spelling and its place. A token with a mark
that a binder of the quote binds has the name `$quote_`, the mark, `_` and
the spelling (`quoted`). `bindName` of `IndexedSourceBodies.lean` admits a
binder with that prefix (`quotePrefix`) without the test of a source name.
No token of a source has such a name, and the reader of the source text
compares every name outside an expansion with its file, so the kernel alone
makes one. `reference` resolves each other token with a mark in the module
of the macro (`Index.resolve`). The head of a call is such a token also
where a binder of the quote has its spelling, as `target` of
`Effects/Expand.lean` reads it for the token replay, and the entry is an
error there too (`E_MAIN`). Outside the head of a call the token replay
reads a name as a binding, a constructor without a part or the kind of an
IO error, so a function there is an error (`E_NAME`). For a function,
`reference` keeps the spelling where the same lookup from the module of the
function gives the same target. Else `absolute` gives the function the path
from the root of its package, or from the first alias of a dependency of
the package of the function, and the lookup of that path from the module of
the function must give the same target. A function with the short name of
an operator family, such as `add`, always has its path: the ordinary
checker reads the short name as the family.

The token replay reads a name of the language, such as `len`,
`Option::Some` and `IOError::Os`, before every declaration, and partly by
its text alone. The ordinary checker reads a declaration, an import and a
dependency of the module before such a name. So `builtin` keeps the name
only where the module of the function has none of them with its first part
(`taken`). It reads the tables of the index, which hold every declaration
and import of a token-bearing module, the modules and the dependencies of
the package. An import whose entry is the name of the language itself, such
as the import of `String` from the library of text, takes nothing. The names of `shared`, `IOError::Name` and `ErrorKind::Name`
are the names that both checkers have, and `Option::Some` becomes `Some`.
The same test holds for the types of a binding that the ordinary checker
reads by their names (`typeNames`) and for a pattern `IOError::Name`. `record` keeps the first part of each kept name for the
test of the bindings.

A form without a tree of the ordinary wire, a name without such a path and
a name of the language that the module of the function has taken are the
result `outside` with a reason, and the function leaves the table with a
note. A statement that is a value becomes a binding without a name and with
the annotation `Unit`.

`withExpansions` puts each tree in the node of its call as the field
`value`, and `Indexed.Wire.function` decodes the row again. So the choice
of the checker reads the names of the function with its expansions, and a
binding of the function with a recorded name is an error (`E_DUPLICATE`).
`keepRows` puts the row with the expansions in the projection. The reader
of the source text (`MethodBodyText.lean`) reads the path, the `!` and the
balanced tokens of a call, and it compares nothing with the expansion. The
body checker reads an `expansion` as its value
(`IndexedFunctionBodies.lean`). A `macroCall` there is a call in a request
without the tokens of its file (`E_PROTOCOL`). `typeCheck` gives a
diagnostic of the ordinary checker the names of the quotes as the macro
spells them (`quoteSpellings`).

An expansion is a tree of ordinary expressions. Core, MidIR and the LLVM
model have no form for a macro call. `tests/ordinary_macros.lean` has the
public commands and the changed requests.

> **Implementation note.** The parser of the token replay reads the
> arguments and the quotes, and the tree names a declaration by a spelling.
> So the forms of an expansion are a list, and a helper of a macro needs a
> path from the function. [History](#history) names the issues.

### Early returns

The source expression of a [`?`](../language/expressions.md#propagation-expressions)
is `propagate` (`IndexedFunctionSource.lean`). Core has no term and MidIR no
operation for it. `propagate` of `IndexedFunctionBodies.lean` checks the
types and gives `operand?` the term of a `let`: it binds a symbol to the
operand and reads the value of the result. It marks the symbol in the state
of the body (`propagated` of `IndexedFunctionState.lean`).

`IndexedEarlyReturn.lean` makes control flow from the marks. Each marked
`let` becomes a step: the function tests the result, goes on with its value
and otherwise jumps to the label of the body with the error
(`Input.returns`). A term of Core has no jump to a label outside it. So the
pass turns a term with a mark into the steps that run before it and a
remaining term without a mark:

- The steps have the order in which the term evaluates its parts. A part
  without a mark stays in the remaining term, so it runs after the steps of
  the parts behind it. No program observes that, because a term of Core is
  pure and total.
- A step in a branch of a conditional runs in that branch. The branches
  then meet at a join whose parameter is the value of the conditional.
- A condition with a step in an operand of `&&` or `||` becomes one branch
  for each operand (`Condition`), and its comparisons stay conditions of
  branches. The search for the rank of a loop and the kernel's check of the
  rank read them there.

The body checker calls `flow` for the steps of a loop before it looks for
the rank, and `complete` for the body of a function. `complete` leaves what
precedes the first step in front of the control flow (`whole`), because a
piece of control flow creates no geometric object. An object after the first
step is an error there.

The pass runs before the typing audit of the exact returned Core, and the
audit checks its output like every other body. No theorem relates a `?` of
the source to the jump. `tests/propagation.lean` compares the results of
both checkers for the positions of a `?`, and it has the loops, the
diagnostics and the changed requests.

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
- Macro calls in ordinary functions come from step 3a of
  [#1323](https://github.com/MGYamada/Vastitas/issues/1323).
  [#1361](https://github.com/MGYamada/Vastitas/issues/1361) owns the forms
  that an expansion and the tokens of a call do not have,
  [#1362](https://github.com/MGYamada/Vastitas/issues/1362) the names of an
  expansion, which go by their spelling, and
  [#1363](https://github.com/MGYamada/Vastitas/issues/1363) a call as a
  statement.
- The early returns come from step 3b of
  [#1323](https://github.com/MGYamada/Vastitas/issues/1323).
  [#1343](https://github.com/MGYamada/Vastitas/issues/1343) lists the forms
  that the indexed language does not have.
