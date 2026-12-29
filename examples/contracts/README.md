# Comparing pure specifications

Use Lean 4.35.0 and run from the repository root.

```sh
lake build vastitas-check cli.Tests
v=target/lake/release/vastitas-check
d=examples/contracts
$v contract check $d/strong.spec
$v contract compare $d/strong.spec $d/weak.spec
$v contract compare $d/weak.spec $d/strong.spec
$v contract compare $d/strong.spec $d/length.spec
$v contract compare $d/restricted.spec $d/weak.spec
python3 scripts/check_contract_compare.py
```

The command reads one bodyless unary fn per file (4096 bytes maximum).
It accepts List<Int> as input and output in this specification language only.
The parameter names can differ. The operation names must match.
Write `requires { P }` and `ensures { Q };` with braces around each predicate.
Omitting the entire requires clause defaults to true. Only ensures can refer to result.
Use true, false, &&, ||, sorted(list), nonempty(list), permutation(a,b)
and sameLength(a,b). Sorting uses nondecreasing integer order. Permutation
compares sorted lists with all repetitions retained.

A refines B if B.pre implies A.pre and B.pre together with A.post implies
B.post. The Lean theorem Vastitas.Contract.proves_sound covers this rule on
formulas. The decision procedure removes true and projects conjuncts.
It treats each disjunction as a single formula. It cannot derive length
preservation from permutation. Counterexample search evaluates both contracts
on lists of length 0 through 3 over 0, 1 and -1. No witness and no derivation
gives unknown. All three judgments exit successfully. Invalid specifications
fail with a diagnostic.

This command checks types and compares relations. It does not validate a
function body, generate runtime checks, or send a wire request. The theorem
does not verify parsing, native execution or the implementation of sorting.
The check and build commands retain their existing capability syntax.
