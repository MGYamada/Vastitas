# Compiler architecture

This chapter names the components of the compiler. It says what each
component receives and produces, what the compiler relies on each component
for, and which path a program takes from its source files to an executable.
Each step of that path links the chapter that describes it. The rules of the
language are in the Vastitas Reference.
[Guarantees](../language/guarantees.md) states what acceptance means, and
[Verification boundaries](../verification.md) states what is proved.

## Components

The [frontend](../appendix/glossary.md#frontend) is the native program `vastitas`.
Lean parses the command line, reads bounded inputs, starts the kernel and
installs the output. Lean also loads packages, parses the source files, checks
the lexical scopes of a flat unit and writes the
[wire request](../appendix/glossary.md#wire-protocol).
The **driver** is the rest of the frontend. It reads the command line and the
input files, starts the kernel, shows the diagnostics, runs the native build
and writes the output file. The [kernel](../appendix/glossary.md#kernel) is a
separate Lean program, `vastitas-kernel`. A **code generator** is a function
of the kernel that validates and prints LLVM assembly for a checked program. A **native
runtime** is a library that a generated program links. An **arena** is an
object of the storage runtime that holds buffers of a generated program. The
generated `main` creates an arena at its start, when an operation of the
checked entry needs one, and closes it at its end.

| Component | Directory | Receives | Produces |
| --- | --- | --- | --- |
| Package loader, parser and resolver | `cli/Frontend.lean`, `cli/Frontend/` | An entry file with ordered libraries, or a manifest | One wire 10 request or positioned diagnostics |
| Driver of the frontend | [Lean CLI](../internals/driver.md#the-command-line), `cli/Driver.lean`, `cli/Checker.lean`, `cli/Files.lean`, `cli/Kernel.lean`, `cli/Process.lean`, `cli/LLVM.lean`, `cli/Build.lean`, `cli/Build/`, `cli/Identity.lean` | The command line, the manifests and the source files | The request, the diagnostic lines, the LLVM object and the output file |
| Kernel | `lean-kernel/Main.lean`, `lean-kernel/VastitasKernel/` | One request on standard input and a check or LLVM action | One response on standard output: acceptance or one diagnostic |
| LLVM generator | `lean-kernel/VastitasKernel/LLVM/Emission.lean` | The checked program and target header | Checked LLVM assembly or an explicit rejection |
| Verification modes | `cli/Verification.lean`, `cli/Verification/` | The proof input of a checked program, the oracle and the pinned proof tools | A receipt, or an error before any output |
| Kernel runtime | `IndexedRuntime.lean`, `AlgebraRuntime.lean`, `SmoothRuntime.lean` and `FrameRuntime.lean` in the kernel | Calls of a generated program | The values of descriptor objects, points and morphisms, of exact polynomial algebra, of smooth maps and of coordinates and matrices in frames |
| [Generated runtime](../internals/driver.md#the-generated-runtime) | `cli/Runtime.lean` and `cli/Runtime/` | Runtime calls of the checked program and its target | The LLVM module and separate runtime object |
| Primitive runtime | `PrimitiveRuntime.lean` in the kernel, `cli/Runtime/Primitive.lean` | Calls of indexed primitives in an LLVM program | The values of the kernel runtime through the generated adapter |
| [Storage runtime](../appendix/glossary.md#storage-runtime) | `cli/Runtime/Storage.lean` and the ABI in `lean-kernel/native/` | Calls of a generated resource program | Buffers in an arena, with checks before each access |
| [Numerical runtime](../appendix/glossary.md#numerical-runtime) | `cli/Runtime/Gemm.lean` and `cli/Runtime/OpenBLAS.lean` | Calls of a generated numerical program | Scalar products, diagonal pairing and matrix products through OpenBLAS |
| Proof oracle | `lean/` | The definitions of the kernel | Theorems about those definitions. It has no executable |
| Mathematical bridge | `lean-bridge/` | The definitions of the kernel and of the oracle, and mathlib | Theorems that relate those definitions to mathlib's mathematics |
| Standard library | `stdlib/` | — | A package of `.vast` sources. The compiler gives it no privilege |

The kernel never reads a source file or a manifest. The frontend never
accepts a program. The [oracle](../appendix/glossary.md#oracle) and the
[mathematical bridge](../appendix/glossary.md#mathematical-bridge) never run
during a compilation or in a generated program.

## From source files to an executable

1. **Command line.** `vastitas check` or `vastitas build` names an entry file
   with its libraries, or a manifest. For `build` the driver checks the output
   path before it reads an input.
   [The command line](../internals/driver.md#the-command-line).
2. **Reading.** In [flat mode](../appendix/glossary.md#flat-mode) the driver
   reads the entry file and the libraries, and then parses them. In
   [manifest mode](../appendix/glossary.md#manifest-mode) it reads and parses
   one file at a time: a manifest, the packages that it depends on, and then
   each module file of the package. It bounds the number and the size of the
   inputs. [Reading inputs](../internals/driver.md#reading-inputs) and
   [Loading packages](../internals/driver.md#loading-packages).
3. **Parsing.** The parser reads each file by itself. In flat mode the
   resolver then checks the names of the whole program. In manifest mode
   the parser leaves every path unresolved.
   [Parsing](../internals/driver.md#parsing).
4. **Request.** The driver serializes one JSON request of the one wire
   protocol, the schema epoch 10. Whether the request carries
   `legacy_geometry` follows from the declarations of the program and, in
   manifest mode, from the `geometry_compat` export of a manifest.
   [Flat programs and the legacy geometry](../protocol.md#flat-programs-and-the-legacy-geometry).
5. **Checking.** The driver starts the kernel with the mode `check` or
   `llvm-build` and writes the request to its standard input. The kernel scans the
   text, reads its version, decodes it and checks the whole program.
   [The wire protocol](../protocol.md) describes the decoder. The checks are
   in these chapters:
   - names, modules and packages:
     [Package namespaces](../protocol.md#package-namespaces);
   - generics, dispatch and function values:
     [Checking pipeline](../internals/checking-pipeline.md);
   - indexed declarations, edit authority over them and the Core:
     [The indexed checker](../internals/indexed-checker.md);
   - resource functions: [Resource checking](../internals/resource-checking.md)
     and [Checked storage and resource calls](../storage/checked-storage.md);
   - numerical statements: [Numerical backend](../internals/numerical-backend.md).
6. **Generation.** For a build, the kernel validates LLVM assembly for
   the accepted program and the host target. A program beyond a limit of
   the translation receives `E_LIMIT`. Plain `check` ends before generation.
7. **Native build.** After any requested proof replay the driver compares
   the complete staged bytes, passes the checked buffer to libLLVM and
   links the object. [The native build](../internals/driver.md#the-native-build).
8. **Output.** The driver installs the finished executable by atomic rename.
   [Output files](../internals/driver.md#output-files).

## The checker route

`lean-kernel/Main.lean` reads the version of the request first. A request of
another version than the schema epoch is an error (`E_PROTOCOL`)
([Other versions](../protocol.md#other-versions)); every other request takes
the one route below.
[The public checker route](../verification.md#the-public-checker-route)
states the theorems on its entry points.

Every action calls `ResourceSource.Wire.typeCheck` in
`lean-kernel/VastitasKernel/TypeChecker.lean`. It selects the entry rule,
checks the package once and returns a `TypedProgram`. The result records
the `Wire.check` equation for the decoded program, including the authority
and resource checks. A dependency with macros also needs token replay
and body checking. It does not cause another check of the caller.
Revision output, inspection and generation consume the same result.
`LLVM.Emission.emit` takes its checked input and `Effects.Native.emitChecked`
takes its elaborated module when the entry itself uses the token language.
For the functions of ordinary modules that such an entry calls,
`LLVM.Callees.emit` in `lean-kernel/VastitasKernel/LLVM/Callees.lean` takes
the same checked input and returns a
[second module](../protocol.md#token-bearing-modules).
The former source renderer is a model for historical proofs and has no
compiler action.
[Check before generating](../language/guarantees.md#check-before-generating)
states the guarantee and its evidence.

## What the compiler relies on each component for

| Component | The compiler relies on it for | Evidence |
| --- | --- | --- |
| Parser and resolver | The request is the program that the source files denote | Tested. Not Proved: the [assumption registry](../spec/assumptions.md) lists the frontend |
| Driver | It reads the files that the command names, runs a kernel of its own build, compiles the checked LLVM bytes and replaces only the output file | Tested by the tests that [The driver](../internals/driver.md) names |
| Kernel | Acceptance: every rule on names, types, dispatch, authority and resources | Implemented and Tested. Proved for the properties that [Verification boundaries](../verification.md) states |
| Code generators | The generated source is the program that the kernel checked | The repeated check is Proved to precede every returned source. That the source computes what the Core denotes is Tested, not Proved |
| Kernel runtime | The values of the operations that generated programs call: Lean definitions of the kernel | Proved for the properties that Verification boundaries states: [Primitive and package semantics](../verification.md#primitive-and-package-semantics), [Exact affine algebra checker](../verification.md#exact-affine-algebra-checker) and the [oracle theorems](../verification.md#oracle-theorems) of the smooth runtime. Tested otherwise |
| Storage and numerical runtimes | The effects of the generated storage operations and the generated GEMM adapter | [Memory model and fixed bounds](../internals/driver.md#what-the-memory-proofs-cover) Proved. Native execution Tested, in part under sanitizers |
| Lean toolchain, Lake and the C compiler | The kernel executable runs the definitions of the kernel, and a generated program runs its source | Trusted. [Native refinement](../appendix/glossary.md#native-refinement) is not Proved |
| Arithmetic of the Lean runtime | The rational and integer operations of the kernel runtime: Lean core `Rat` and the GMP library | Trusted |
| OpenBLAS | The matrix products of a numerical program | Trusted. Tested by the checks of the [native GEMM adapter](../internals/numerical-backend.md#native-gemm-adapter) |
| Proof oracle | Nothing during a compilation. Its theorems say what acceptance implies | Lean's type checker checks each proof. An audit admits the axioms `propext`, `Classical.choice` and `Quot.sound` only |
| Mathematical bridge | Nothing during a compilation. Its theorems give mathematical meaning to kernel definitions | Lean's type checker, an audit of its own with the same three axioms, and mathlib at a pinned commit |

A fault of the frontend can change which program the kernel checks. It cannot
make the kernel accept a request that breaks a rule. The third rule of
[Check before generating](../language/guarantees.md#check-before-generating)
states why.
[What is outside these claims](../verification.md#what-is-outside-these-claims)
lists what no theorem covers.

The [assumption registry](../spec/assumptions.md) has five entries. Four have
a row above: the parsing of the frontend, the Lean-to-C toolchain with the C
compiler, Lean core `Rat` with GMP, and mathlib, in the row of the bridge.
The fifth is the reflection of the promotion fixture, which
[Promotion proofs and fixture](../internals/checking-pipeline.md#promotion-proofs-and-fixture)
describes. The registry has no entry for the driver, the generated runtime
or OpenBLAS.

## Dependencies

| Package | Depends on |
| --- | --- |
| Root Lake package `vastitas` | The pinned Lean toolchain, the local build of the kernel, a C compiler and the [connection to LLVM](../internals/driver.md#the-connection-generated-from-lean). `cli/Identity.lean` reads `lean-kernel/lean-toolchain` and the sources of the kernel executable and of the proof oracle. The executable includes the [runtime generator](../internals/driver.md#the-generated-runtime), including the stream host and optional GEMM adapter, and the primitive archive. The test program is linked from `tests/` and the modules of `cli/` |
| Rust package in `llvm/connection` | `llvm-sys` 231.0.1 only |
| Lake package `vastitas_kernel`, `lean-kernel/` | The Lean distribution only |
| Lake package `vastitas_oracle`, `lean/` | `vastitas_kernel` only |
| Lake package `vastitas_bridge`, `lean-bridge/` | mathlib at a pinned commit, `vastitas_kernel` and `vastitas_oracle` |

- Every Lake package pins the same Lean toolchain in its `lean-toolchain`
  file, and each keeps its `lake-manifest.json`.
- The kernel and the oracle import neither mathlib nor the bridge. The
  dependency of the bridge on them is one way.
  [ADR 0001, section 9](../adr/0001-mathematics-first-stdlib.md#9-mathematical-alignment-and-oracle-dependency-independence)
  holds this policy, with an amendment on the bridge.
- The driver generates the storage runtime and the numerical adapter. The kernel and the oracle are independent of both.
- No compilation needs mathlib, and `check` needs no OpenBLAS. A build
  links the storage runtime when the checked entry uses an arena. It links
  the numerical runtime and OpenBLAS when the entry point reaches a
  [product statement](../appendix/glossary.md#product-statement): the
  native plan of the entry then holds a `gemm` or a `diagonalPair`
  instruction, or its runtime-shape events hold a GEMM.
- The frontend and the kernel read their common bounds from
  `lean-kernel/compiler-limits.json` when Lean elaborates them. `limits` in
  `cli/Frontend/Syntax.lean` holds those of the frontend. The bounds on the forms
  of resource functions are literals of `cli/Frontend/Resource.lean` and
  `cli/Frontend/Packages.lean`.
  They repeat literals of the kernel's decoder and checker.

`scripts/check_boundaries.py` checks these dependencies: the toolchains, the
Lake configurations and manifests, and the imports of the kernel, the
runtime generator, the oracle and the bridge. Each generator module can
import `Init`, `Std` and other modules under `cli.Runtime`. The Lean runtime
modules in the kernel also stay independent of other compiler modules. [Independent mathematical bridge](../verification.md#independent-mathematical-bridge)
describes the check of the bridge.

## Evidence

Implemented: every component of this chapter. Tested:

- `tests/compiler.lean::backend_is_required_and_failure_has_no_frontend_fallback`
  runs `check` with a kernel executable that does not exist and requires
  `E_BACKEND`.
- `tests/driver_hardening.lean::kernel_build_identity_fails_closed` gives the
  driver responses without a build identity, with another digest and with
  another Lean version. It requires an error for an accepted program and a
  note on the diagnostic of a rejected one.
- `tests/protocol_shape.lean` adds an unknown field to each record shape of a
  request and requires `E_PROTOCOL` from the kernel.
- [The migration suite](https://github.com/MGYamada/Vastitas/blob/main/tests/llvm_migration.lean) exercises flat and manifest builds, removal of
  the source endpoint and refusal without output replacement.
- `python3 scripts/check_boundaries.py` runs in CI before and after the Lean
  builds.

[Run compiler, proof and native checks](validation.md) lists the commands for
each component.

The [Compiler IR v1 specification](../spec/compiler-ir.md) states the
[LLVM compiler path](#llvm-compiler-path) from accepted Core through MidIR to
LLVM IR, and its claims carry their own statuses. Native execution requires additional assumptions.

## History

The page was a table of directories with a summary of the proof boundary.
That summary is in [Verification boundaries](../verification.md), and the
description of the geometry library is in
[The indexed checker](../internals/indexed-checker.md#geometry-standard-library-declarations).
The temporary `stdlib/indexed` entry point of the geometry library has been
removed, and `stdlib` exports geometry and arithmetic together. General
mathematics of schemes and manifolds is Planned under
[#211](https://github.com/MGYamada/Vastitas/issues/211).

## LLVM compiler path

The [Compiler IR v1 specification](../spec/compiler-ir.md) defines the LLVM
pipeline. v0.1.0 ships it as `build --llvm-preview`, for the scope that the
[admission index](../v0.1.0-admission.md) records as complete, and defers the
rest to v0.2.0. The pipeline takes the accepted Lean Core as input. One typed
MidIR has optimization and execution phases, and Lean stage validators relate
each phase to its input and the execution phase to the LLVM text. The
production MidIR with its complete opcode registry and translation validation
is deferred to v0.2.0. Both compiler verification modes prove
the LLVM module that the preview publishes. LLVM, the linker and the foreign
runtime have separate premises. From v0.1.1, `build` uses this LLVM path exclusively.
