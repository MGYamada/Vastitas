# Introduction

> From **v0.1.1**, Vastitas uses LLVM for all executable builds. Some examples describe
> language behavior that you can still check but cannot compile yet. Builds
> of those examples report `E_UNSUPPORTED`. Start with the
> [executable example](guide/hello-vastitas.md).

*A Language for Math 2.0 and Physics 2.0.*

Vastitas compiles mathematical programs written in `.vast` to native
executables. Lean handles the command line, reads files and parses a single
source with its `--lib` inputs. Rust parses packages selected with
`--manifest-path`. An independent Lean kernel
then checks the whole program before any code is generated. This book
teaches the language, states its rules and says what backs each statement
about the compiler.

## Who this book is for

This book is for two kinds of reader:

- people who want to write and run `.vast` programs;
- contributors who need to know what the compiler checks and what it does
  not.

The first chapters assume some experience with a typed programming language.
The geometry and numerical chapters use some linear algebra and algebraic
geometry, and each chapter explains what it needs.

## Design goals

Vastitas has five design goals. Each names the language that sets the
standard for one side of the design:

- Syntax like Rust
- Experience like Julia
- Philosophy like Haskell
- Verification like Lean
- Performance like C/C++

The goals are aims. They say where the design is heading, and they are not
claims about what exists. [What exists today](#what-exists-today) says what
the compiler does and what backs it.

**Fast like C** is the name of the performance goal, and it has the highest
priority among the design goals. It names a C/C++-class target. A
mathematical abstraction must admit native code with the storage access,
the allocation behavior and the numerical kernel calls of a competent C
implementation of the same computation. The goal constrains the design from
the start. It asks for explicit layouts and aliases, for destinations and
scratch space that a caller supplies and reuses, and for visible costs of
allocation, packing and retention. Fast like C does not assert that programs
reach the performance of C.
[Storage and ownership](storage-ownership.md#fast-like-c) states the goal
and its rules, and
[Performance evidence and acceptance](storage-ownership.md#performance-evidence-and-acceptance)
says what a comparison with C must show.

## Principles

Four principles run through the book:

- **Check before generating.** The kernel trusts no name and no annotation
  of the frontend. It resolves every name, assigns every identity and checks
  every body itself, including a body that no call reaches. `vastitas build`
  generates an executable only from a program that the kernel accepts.
  [Check before generating](language/guarantees.md#check-before-generating)
- **Mathematical identity is nominal.** Two spaces with equal dimensions are
  still different spaces, and a point remembers the object that it lies on.
  [Nominal identity](language/guarantees.md#nominal-identity)
- **Nothing implicit.** No value converts implicitly from one number type to
  another. Numerical and storage operations never insert a conjugation, a
  metric, a copy or an allocation for you.
  [Nothing implicit](language/guarantees.md#nothing-implicit)
- **Bounded and finite.** Every function of an accepted program ends. The
  compiler has fixed limits on the size of a program and on the work of
  checking it. It rejects a program beyond a limit and never accepts a part
  of one. The limits do not bound the time or the memory of a check.
  [Termination](language/guarantees.md#termination) ·
  [Limits](language/limits.md)

## What exists today

The repository holds the compiler, the standard library in `stdlib/` and
the programs in `examples/`. The book keeps four kinds of statement about
them apart:

| Kind | Meaning |
| --- | --- |
| Implemented | The compiler accepts it and generates code for it. |
| Tested | A regression test in the repository exercises it. |
| Proved | A Lean theorem states it, under the assumptions listed in [Verification boundaries](verification.md). |
| Planned | A GitHub issue proposes it. It is not available yet. |

Every part of the language in the next table is Implemented and Tested: the
compiler builds programs of that part, and the tests of the repository run
them. The tests that call a matrix product run in the numerical jobs of the
continuous integration, with the pinned OpenBLAS library. The table says what is Proved about each part. The linked
sections state the theorems and their assumptions, and this summary adds
nothing to them.

| Part of the language | Guide | Proved |
| --- | --- | --- |
| Functions, integers, pairs, dispatch, abstract types and function values | Chapters 2 to 5 | In the kernel's evaluator, every function of the Core that the kernel builds from a checked program ends with a value of its result type. The method that a call selects does not depend on the order of the method records that the kernel receives. [Evaluation](verification.md#indexed-term-function-and-checked-program-evaluation) · [Code generation entries](verification.md#code-generation-entries) · [Dispatch](verification.md#stage-1a-finite-dispatch-and-checker-composition) |
| Packages, modules and edit authority | Chapters 1 and 6 | Each grant, delegation and transfer that the kernel records for an accepted program is issued by the module that declares it, and its recipient is the module that the declaration names. [The public checker route](verification.md#the-public-checker-route) |
| Indexed declarations and the geometry library | Chapter 7 | Evaluation preserves the type of a value, and in that type a point and a morphism keep both of their objects. [Evaluation](verification.md#indexed-term-function-and-checked-program-evaluation) · [Code generation entries](verification.md#code-generation-entries) |
| Presented affine geometry over the rational numbers | Chapter 8 | Two polynomials that the compiler finds equal are the same function. A declared fiber product has the universal property of a fiber product, and a declared open subset is the localization of its object. [Presented affine geometry](verification.md#exact-affine-algebra-checker) · [Acceptance record](stage2-acceptance.md) |
| Smooth affine geometry with rational coefficients: polynomial smooth maps, covectors and vectors at rational points, reverse pullbacks, and named metrics with checked evidence. The kernel compiles each reverse pass that it can read and checks the result again | Chapter 9 | The chain rule for pullbacks, the agreement of the saved and the recomputing reverse pass, the comparison of the pullback with the derivative of real analysis, and the meaning of metric evidence. The theorems also state what each generated reverse function computes. That a whole compiled program agrees with its source is Tested, not Proved. [Smooth affine geometry](verification.md#smooth-affine-geometry-and-reverse-pullbacks) · [Acceptance record](stage3-acceptance.md) · [Compiled reverse passes](reverse-core-acceptance.md) |
| Gluing two charts: smooth opens, glued objects over the rational numbers and over the real numbers, covers with a unit-ideal identity, and separation, manifold and projective claims with exact witnesses | Chapter 9 | An accepted gluing has a chart transition that respects the relations and is inverse to its inverse, between opens of the site of its implementation. An accepted cover and an accepted witness satisfy their identities; in Mathlib the polynomials of a cover generate the unit ideal, and a witness makes the ring map from the two charts to the overlap onto. A projective claim has charts that are isomorphic to the standard charts and agree on the overlap. Gluing declarations change no value of a primitive. The same generated code without them is Tested, and the glued scheme in Mathlib is Planned. [Gluing two charts](verification.md#gluing-two-charts) · [Acceptance record](stage7-acceptance.md) |
| Frames and physical dimensions: constant and polynomial frames of smooth affine objects, arrays and map arrays that keep their frames, change of frame, and the physical dimensions of `nature::dimension` | Chapter 10 | Decoding undoes encoding, the transitions compose, change of frame and the chain rule hold in frames, and the pairing does not depend on the frame, for the values that accepted programs compute. A frame is a basis at every real point, and a map array is the matrix of the derivative of real analysis in two frames. An accepted physical interpretation evaluates to the Gram matrix of its metric with terms of one dimension. A frame declaration leaves every primitive that does not name it as it is, and a declaration of a physical dimension leaves every primitive and every declaration of another kind as it is. That generated code is the same without physical dimensions is Tested. [Frames and physical dimensions](verification.md#frames-and-physical-dimensions) · [Acceptance record](stage4-acceptance.md) |
| Spectral observations: polynomial matrix fields of free modules on smooth affine objects, their characteristic polynomials and module actions, trace powers and coefficients as smooth maps, and simple eigenvalues on a chart certified by a gap witness | Chapter 10 | An accepted spectrum satisfies the identities of its characteristic polynomial and its adjugate, Cayley–Hamilton among them, and at a rational point of the chart of an accepted branch every rational eigenvalue is simple. An invariant is the trace power or the coefficient of its field, and the differential of the trace of the square of the example is the covector (4x, 4y) at every rational point; its gradient through the metric of the program is Tested. The eigenprojector at a branch point is an idempotent of trace one that commutes with the field, and its columns that are not zero are eigenvectors for the eigenvalue. The differential of the eigenvalue has its implicit-function and Hellmann–Feynman forms. The characteristic polynomial is that of real analysis, and a trace power is the trace of the power of the field. For a symmetric field the compiled reverse pass of a trace power computes the Daleckii–Krein cotangent, under the premises of the compiled reverse entries, and for the field of the example that cotangent is (4x, 4y) at every real point. The differential of an eigenvalue is the derivative of every differentiable branch through the point; that such a branch exists is not Proved. [Spectral observations](verification.md#spectral-observations) · [Acceptance record](stage5-acceptance.md) |
| Physical models: a symmetric two-level field with a dephased transition average checked against the trace form of its branch, conventions and models that record what the field means, calibrations with fingerprints, datasets with a coverage factor, and recorded comparisons | Chapter 10 | An accepted transition average satisfies the identities of its closed form with the trace form of its branch, and `average_at` gives its value on the chart and the failure value off it. An accepted model has valid references, an accepted comparison records the fingerprint of its calibration and the verdict that the inequality decides, and the model and its data change no validity or value of the standard library. An accepted average is the sum of the squared entries of the eigenprojectors of the real symmetric field at every real point of its chart. The code of a stale comparison and the same generated code without the model and its data are Tested. [Physical models](verification.md#physical-models) · [Acceptance record](stage6-acceptance.md) |
| Storage and resource programs | Chapter 11 | Four facts about the model of storage that the kernel keeps. Every access lies in its allocation. A read finds initialized bytes. Two active loans of which one writes do not overlap; a loan with a live child gives no access. An accepted entry point leaves no allocation and no loan. [Storage](language/guarantees.md#storage) · [What is outside these claims](verification.md#what-is-outside-these-claims) |
| Numerical maps: real and complex matrix products, transforms, metrics, tensor networks and contraction trees | Chapter 12 | The checked operations keep the objects and the bases of their maps, and the kernel schedules a network or an evaluation with the conjugation flags of its operands. No theorem states a property of a floating-point result or of the BLAS library. [What is outside these claims](verification.md#what-is-outside-these-claims) · [Acceptance record](stage1-acceptance.md) |

Four limits hold for every row:

- That an executable computes what the checked program denotes is not
  Proved. The Lean compiler and the C compiler are trusted for it, and the
  tests that build and run programs exercise it.
- That the frontend sends the kernel the program that the source denotes is
  Tested, not Proved.
- The kernel builds its Core from the checked program. That this Core
  computes what the generics, the function values and the lambdas of the
  source denote is Tested, not Proved.
- A theorem about an accepted program is about the request that the kernel
  checks, or about the program that the kernel builds from it. No theorem
  is about the memory, the running time or the floating-point arithmetic of
  a machine.

[Guarantees](language/guarantees.md) states each guarantee of the language
with its evidence, and [Verification boundaries](verification.md) each
theorem with its assumptions.

Planned are the later targets of the [roadmap](guide/historical-roadmap.md):
bundles beyond global frames, tensor diagrams with a monoidal model, spectral
observations beyond exact polynomial matrix fields, a physical model under a
named solver with a numerical error bound, and gluing beyond two charts.

[Specifications](specifications.md) record properties of the standard
library and of language constructs, apart from their code. Each claim about
a property has one of six
[claim statuses](specifications.md#claim-statuses). They keep Tested and
Planned and add Assumed and Not claimed. They divide Proved by where the
theorem lives: in the proof oracle or in the mathematical bridge, which uses
mathlib.

## How to read this book

The book has four parts.

The guide, chapters 1 to 13, teaches the language in order. Its complete
programs are files under
[`examples/`](https://github.com/MGYamada/Vastitas/tree/main/examples) that
the tests build and run. Many chapters have a note "What is checked", which
says what the compiler checks for the constructs of the chapter and what
backs it. A chapter ends with a See also list of the Reference sections that
hold its rules.

The Vastitas Reference states the rules of each construct. Its chapters
follow the guide:

| Chapter of the guide | Reference |
| --- | --- |
| 1. [Getting Started](guide/getting-started.md) | [Programs](language/programs.md) · [Packages](packages.md) |
| 2. [Values and functions](guide/values-and-functions.md) | [Lexical structure](language/lexical-structure.md) · [Items](language/items.md) · [Functions](language/functions.md) · [Statements](language/statements.md) · [Expressions](language/expressions.md) · [Types](language/types.md) |
| 3. [Control flow and pairs](guide/control-flow-and-pairs.md) | [Expressions](language/expressions.md) · [Types](language/types.md) |
| 4. [Generics, methods and dispatch](guide/dispatch.md) | [Generics and dispatch](stage1a.md) |
| 5. [Independent functions and specialization](guide/function-values.md) | [Function values](stage1b.md) |
| 6. [Packages, modules and edit authority](guide/modules-and-authority.md) | [Names and paths](language/names-and-paths.md) · [Modules](language/modules.md) · [Edit authority](language/edit-authority.md) |
| 7. [Indexed declarations and the geometry library](guide/indexed-geometry.md) | [Geometric types](language/geometric-types.md) · [Indexed declarations](indexed-source.md) |
| 8. [Presented affine geometry](guide/affine-geometry.md) | [Presented affine declarations](affine-geometry.md) |
| 9. [Smooth geometry and reverse pullbacks](guide/smooth-geometry.md), with [Gluing charts](guide/gluing.md) | [Smooth affine declarations](language/smooth-declarations.md) · [Gluing declarations](language/gluing.md) |
| 10. [Frames and physical dimensions](guide/frames-and-dimensions.md), with [Matrix fields and their spectra](guide/spectral-observations.md) and [A physical model and its data](guide/physical-models.md) | [Frames](language/frames.md) · [Physical dimensions](language/physical-dimensions.md) · [Spectral observations](language/spectral-observations.md) · [Physical models](language/physical-models.md) |
| 11. [Storage and resource programs](guide/storage.md) | [Storage and ownership](storage-ownership.md) · [Resource programs](storage/resource-programs.md) |
| 12. [Numerical maps, GEMM, metrics and tensor networks](guide/numerical.md) | [Numerical maps](linalg/maps-and-gemm.md) · [Transforms, evaluation and metrics](linalg/transforms-and-metrics.md) · [Networks, packing and contraction trees](linalg/networks-and-packing.md) |
| 13. [Diagnostics and the CLI](guide/diagnostics-and-cli.md) | [Diagnostics](language/diagnostics.md) · [Limits](language/limits.md) |

[Notation](language/notation.md) explains how the Reference writes syntax
and rules, and [Guarantees](language/guarantees.md) collects what holds for
every accepted program.

The part "How the compiler is checked" describes the
[architecture](development/architecture.md) of the compiler, its
[checking pipeline](internals/checking-pipeline.md), the
[wire protocol](protocol.md) between the frontend and the kernel, the
[proof boundary](verification.md) and the
[specifications](specifications.md).

The appendices hold the [commands](guide/cli.md), the
[diagnostic codes](appendix/diagnostics.md), the
[compiler limits](appendix/limits.md), the independent
[reference models](appendix/reference-models.md), the
[roadmap with the delivery records](appendix/history.md), the
[checks for contributors](appendix/contributing.md), the
[glossary](appendix/glossary.md) and the
[grammar summary](appendix/grammar.md).

| Task | Where to start |
| --- | --- |
| Install the compiler and run a first program | [Getting Started](guide/getting-started.md) |
| Learn the language | [Values and functions](guide/values-and-functions.md) and the chapters that follow |
| Look up a rule | The Reference chapter of the construct, from the table above |
| Look up a command, a diagnostic code or a limit | [Appendix A](guide/cli.md) · [Appendix B](appendix/diagnostics.md) · [Appendix D](appendix/limits.md) |
| Look up a term | [Glossary](appendix/glossary.md) |
| Look up the syntax of a construct | [Grammar summary](appendix/grammar.md) |
| Find what a guarantee rests on | [Guarantees](language/guarantees.md) · [Verification boundaries](verification.md) |
| Make a change to the compiler or the book | [Contributing and validation](appendix/contributing.md) |

Code blocks are labelled with their language: `vast` for Vastitas source,
`toml` for a manifest, `sh` for shell commands and `text` for output. Run
commands from the root of the repository.

## Where the language goes next

The [roadmap](guide/historical-roadmap.md) follows one line of development,
from the coordinate ring of an affine scheme to an observable that is
compared with physical measurements. Each of its steps has an example that
could establish completion, and links to the issues that govern the plan.

Copyright 2026 Vastitas Project Contributors.
[Apache License, Version 2.0](https://github.com/MGYamada/Vastitas/blob/main/LICENSE)
