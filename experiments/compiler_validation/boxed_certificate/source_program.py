"""Spell physical source text and certify public wire decoding for a flat entry."""

from fast_check import official


BIND_TEXT_CHARS = 40
LITERAL_LEAF_CHARS = 24


TRIGGERS = ("resource", "indexed")
WINDOW = max(map(len, TRIGGERS))


def literal_tree(value, leaf, join):
    if len(value) <= LITERAL_LEAF_CHARS:
        return leaf(value)
    middle = len(value) // 2
    return join(literal_tree(value[:middle], leaf, join), literal_tree(value[middle:], leaf, join))


def string_literal(value):
    # Short leaves keep reductions of UTF-8 literal encodings bounded.
    return literal_tree(value, official.lean_string, lambda a, b: f"({a} ++ {b})")


# Prove large UTF-8 extents a chunk at a time, joining their checked sizes.
INLINE_TEXT_CHARS = 1024
TEXT_CHARS_PER_LEAF = 128
TEXT_NODES_PER_MODULE = 128


def char_literal(c):
    escaped = "\\'" if c == "'" else official.lean_string(c)[1:-1]
    return "'" + escaped + "'"


def sized_nodes(value, leaf, join):
    """Visit the physical text's literal chunks and balanced append nodes in definition order."""
    level = []
    for offset in range(0, len(value), TEXT_CHARS_PER_LEAF):
        node = leaf(value[offset:offset + TEXT_CHARS_PER_LEAF])
        level.append(node)
        yield node
    while len(level) > 1:
        parents = []
        for i in range(0, len(level) - 1, 2):
            node = join(level[i], level[i + 1])
            parents.append(node)
            yield node
        if len(level) % 2:
            parents.append(level[-1])
        level = parents


def text_modules(text):
    """Use the physical text's binary append tree and check both sides of every keyword boundary."""
    namespace = "VastitasOracle.CertificatePublicSource"
    leaves, joins = {}, {}
    pending = []

    def chars(value):
        return "[" + ", ".join(map(char_literal, value)) + "]"

    def record(key, table, term, proof, first, last):
        name = f"piece{len(leaves) + len(joins)}"
        pending.append(f"def {name} : String := {term}\n"
                       f"theorem {name}Checked : Checked {name} {chars(first)} {chars(last[::-1])} := {proof}")
        table[key] = name, first, last

    def leaf(value):
        if value not in leaves:
            proof = f"leaf (chars := {chars(value)}) (by rfl) (by decide)"
            record(value, leaves, official.lean_string(value), proof, value[:WINDOW], value[-WINDOW:])
        return leaves[value]

    def join(left, right):
        key = left[0], right[0]
        if key not in joins:
            a, b = key
            proof = f"append {a}Checked {b}Checked (by decide)"
            record(key, joins, f"{a} ++ {b}", proof, (left[1] + right[1])[:WINDOW], (left[2] + right[2])[-WINDOW:])
        return joins[key]

    def render(imported):
        body = "\n".join(pending)
        return f"""import {imported}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.SourceText
open {namespace}
{body}
end VastitasProof.SourceText
"""

    predecessor = namespace
    index = 0
    if len(text) <= BIND_TEXT_CHARS:
        root = leaf(text)
    elif len(text) <= INLINE_TEXT_CHARS:
        root = literal_tree(text, leaf, join)
    else:
        for root in sized_nodes(text, leaf, join):
            if len(pending) >= TEXT_NODES_PER_MODULE:
                name = f"SourceText{index}"
                yield name, render(predecessor)
                predecessor = name
                index += 1
                pending.clear()
    pending.append(f"theorem sourceQuiet : VastitasKernel.AssemblyText.mayHaveExactHeaders {root[0]} = false := "
                   f"noExactHeaders {root[0]}Checked")
    yield f"SourceText{index}", render(predecessor)


def public_program(text_module, model_module):
    return f"""import {text_module}
import {model_module}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
open Lean VastitasKernel ResourceSource VastitasOracle.CertificatePublicSource

theorem scanSource : ExactModelSource.scanFiles sources Source.raw AssemblyText.mayHaveExactHeaders {{}} = .ok {{}} :=
  singleFlat (by decide) SourceText.sourceQuiet

attribute [local irreducible] ExactModelSource.scanFiles in
theorem exactSites : ExactModelSource.check sources Source.raw = .ok () := by
  conv => lhs; whnf
  rw (config := {{transparency := .all}}) [scanSource]
  simp [pure, Except.pure]

theorem publicSource : (Wire.program wire).isOk = true := by
  have eqn : Wire.requestFields wire = Wire.requestFields Source.headerWire := by with_unfolding_all rfl
  apply program_of_sources (raw := Source.raw) _ Source.identities Source.operators physicalInputs
    (by with_unfolding_all rfl) exactSites
  calc Wire.decodeFields wire = Wire.decodeFields Source.headerWire := by unfold Wire.decodeFields; rw [eqn]
       _ = _ := Source.fields

def sourceObligation : Prop := (Wire.program wire).isOk = true ∧ obligation
end VastitasProof
"""
