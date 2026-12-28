# VDTS integer proof pilot

The example in [step.vdts](step.vdts) increments an unbounded integer. A
caller supplies `0 ≤ x ∧ x < 10` and gets both `x < result` and `result ≤ 10`.
The input 9 is valid, and 10 fails the precondition.

## Prove and use a contract

Run from a checkout with the pinned Lean 4.35.0 on PATH.

```sh
lake -d lean-kernel build vastitas-kernel VastitasKernel.IndexedSemantics
lake build vastitas-check cli.Tests
v=target/lake/release/vastitas-check
d=examples/vdts
work=$(mktemp -d)
$v vdts prove "$d/step.vdts" > "$work/Step.lean"
$v vdts replay "$d/step.vdts" "$work/Step.lean"
cp "$d/Use.lean" lean-toolchain "$work/"
(export LEAN_PATH="$PWD/lean-kernel/.lake/build/lib/lean:$work"
 cd "$work" && lean -DwarningAsError=true -o Step.olean Step.lean && lean -DwarningAsError=true Use.lean)
python3 scripts/check_vdts.py
python3 scripts/check_contract_compare.py
```

The generated Lean module defines the function `underlying` and the predicates
`Pre` and `Post`. The one arithmetic proof obligation is

```lean
theorem correct (x : Int) (h : Pre x) : Post x (underlying x) := by
  unfold Pre at h
  unfold Post
  grind [underlying]
```

`verified x h` packages the value and proof as `{r : Int // Post x r}`.
[Use.lean](Use.lean) shows how a caller uses the result. A contradictory
precondition can make the theorem vacuous. A failed proof is inconclusive.

The CLI projects the original header and block and routes those bytes through
the flat frontend. It rejects a projection that needs the surface reader.
It checks the public kernel response and kernel source identity. The generated
checker uses `ResourceSource.Wire.check` on the embedded request. A
`VDTS.Binding` contains the parse and acceptance equations and identifies the
one executable Core function by owner, index, parameter, symbol, types, scope,
operator and literal. Given that binding, `VDTS.certified` connects
`bindArguments` and `Indexed.Core.Semantics.eval` to the verified value and its
postcondition. Fuel 3 covers the scope, binary operation and leaves.

## Compile a library

In the same checkout, build the proof oracle. The target below is an example.
The command emits modeled LLVM IR and requires no native linker.

```sh
lake -d lean build VastitasOracle.Capture
set -- --target-triple aarch64-apple-darwin --data-layout e-m:o-i64:64-n32:64-S128
$v vdts compile "$d/step.vdts" "$@" > "$work/step.ll"
$v vdts compile "$d/step.vdts" "$@" --emit-proof > "$work/StepLLVM.lean"
python3 scripts/check_vdts_llvm.py
```

The compiler sends the same request to the ordinary LLVM checker. It emits
bytes only after Lean checks the Core and LLVM theorems and the generated
checker accepts the actual library. `--emit-proof` writes the checked Lean
module including the LLVM text. Separate commands regenerate their proofs.

`VDTS.llvmCertified` uses the Core theorem and a
`VastitasOracle.VDTSTransfer.Site` for this receipt, target and text. The site
links the exported name and slot to the original Core function, checks the
MidIR integer signature, and carries the public emission and byte-readback
equations. `Composition.Published.refines` and determinism give the same
return value for **every** input satisfying `Pre`. No second arithmetic proof
is needed. The LLVM observation is a call in the ExactFlow model. The native
ABI, LLVM optimizations, runtime and machine code lie outside this theorem.
The library contains no precondition check. Foreign callers must establish
the precondition themselves.

## Scope and trust

The experimental `.vdts` input accepts one unary `Int` helper, optional
`requires { P }`, mandatory `ensures { Q }`, a block containing the parameter
plus or minus a nonnegative decimal literal, and exactly `by grind`. Clauses
admit true, false, conjunction and integer comparisons (<, <=, >, >=, ==) of
the parameter, literals and (in ensures) the result. Limits are 4096 input
bytes and 32 normalized digits per literal. The ordinary check/build grammar
stays unchanged. See issues #967, #970 and #1052.

The Lean theorems take typed evidence as arguments. The CLI runs the
evidence constructors with `#eval` and checks the axiom reports and success
markers. There is no closed kernel proof that the checker succeeds on the
embedded request. Trust the local checkout, pinned Lean and built modules,
frontend projection, predicate translation and generation. The CLI runs
only regenerated code. Replay compares the complete Core proof before
checking it again. Never run an untrusted Lean file directly.
