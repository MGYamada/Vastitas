# VDTS integer proof pilot

Run from a checkout with the pinned Lean 4.35.0 on PATH.

```sh
lake -d lean-kernel build VastitasKernel.IndexedSemantics
lake build vastitas-check cli.Tests
v=target/lake/release/vastitas-check
d=examples/vdts
work=$(mktemp -d)
$v vdts prove "$d/step.vdts" > "$work/Step.lean"
$v vdts replay "$d/step.vdts" "$work/Step.lean"
cp "$d/Use.lean" "$work/"
(export LEAN_PATH="$PWD/lean-kernel/.lake/build/lib/lean:$work"
 cd "$work" && lean -DwarningAsError=true -o Step.olean Step.lean && lean -DwarningAsError=true Use.lean)
python3 scripts/check_vdts.py
python3 scripts/check_contract_compare.py
```

The .vdts suffix marks an annotated source for this experimental command.
Use a single unary Int function, optional requires { P }, mandatory ensures { Q },
a block containing the parameter plus or minus a nonnegative decimal literal,
and exactly `by grind`. Clauses admit true, false, conjunction and integer
comparisons (<, <=, >, >=, ==) of the argument, literals and the result
(only in ensures). Limits are 4096 input bytes and 32 normalized digits per literal.
The ordinary check/build grammar stays unchanged.

The CLI parses the annotations, projects the original header and block, and
reruns the normal frontend on those bytes. The generated Lean checker uses
ResourceSource.Wire.check on that request. It requires one executable Core
function and constructs Shape evidence for the parameter, binding, type,
scope, operator, operand and literal. The certified theorem connects the
shallow Int definition to Indexed.Core.Semantics.eval at fuel 3, enough for
scope, binary operation and leaves. The Subtype retains the postcondition.
The Lean caller in Use.lean consumes this proof. These choices follow the
design in MGYamada/Vastitas issues #967, #970 and #1052.

Trust the local compiler checkout, pinned Lean on PATH, built kernel modules,
frontend projection and predicate translation. The CLI checks the generated
theorem's axiom report and requires a successful Core match. The source-to-wire
projection and generation are tested. They have no end-to-end proof. There is
no runtime enforcement, branch support, code generation or native guarantee.
A contradictory precondition can make a theorem vacuous. An unsuccessful
proof is inconclusive. The CLI admits only its generated code. Replay compares
the complete regenerated text before running it again. Never run an untrusted
Lean file directly. Only the CLI verdict covers the source binding.
