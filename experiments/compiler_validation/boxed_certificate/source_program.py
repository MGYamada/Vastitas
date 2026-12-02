"""Spell physical source text and certify public wire decoding for flat inputs."""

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


def text_modules(texts):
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

    def render(imported, lines):
        body = "\n".join(lines)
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
    def flush(final=False):
        nonlocal predecessor, index
        while len(pending) >= TEXT_NODES_PER_MODULE or (final and pending):
            name = f"SourceText{index}"
            yield name, render(predecessor, pending[:TEXT_NODES_PER_MODULE])
            del pending[:TEXT_NODES_PER_MODULE]
            predecessor = name
            index += 1

    for ordinal, text in enumerate(texts):
        if len(text) <= BIND_TEXT_CHARS:
            root = leaf(text)
        elif len(text) <= INLINE_TEXT_CHARS:
            root = literal_tree(text, leaf, join)
        else:
            for root in sized_nodes(text, leaf, join):
                yield from flush()
        pending.append(f"theorem sourceQuiet{ordinal} : VastitasKernel.AssemblyText.mayHaveExactHeaders "
                       f"{root[0]} = false := noExactHeaders {root[0]}Checked")
        yield from flush()
    yield from flush(final=True)


def program_modules(files, model_module):
    # Identical file contents share a text proof. File coverage still visits each physical row.
    texts = {text: i for i, text in enumerate(dict.fromkeys(text for _, _, text in files))}
    previous = model_module
    for previous, body in text_modules(texts):
        yield previous, body
    scan = "singleFlat (by decide) SourceText.sourceQuiet0"
    if len(files) > 1:
        definitions = ["theorem quietRows0 : ∀ f ∈ expectedFiles0, "
                       "AssemblyText.mayHaveExactHeaders f.text = false := by simp [expectedFiles0]"]
        for row, (_, _, text) in enumerate(files, 1):
            definitions.append(f"theorem quietRows{row} : ∀ f ∈ expectedFiles{row}, "
                               f"AssemblyText.mayHaveExactHeaders f.text = false := "
                               f"quietPush quietRows{row-1} SourceText.sourceQuiet{texts[text]}")
            if row % TEXT_NODES_PER_MODULE == 0 or row == len(files):
                name = f"QuietFiles{row}"
                rows = "\n".join(definitions)
                yield name, f"""import {previous}
import {model_module}
namespace VastitasProof
open VastitasKernel VastitasOracle.CertificatePublicSource
{rows}
end VastitasProof
"""
                previous = name
                definitions.clear()
        scan = f"flatLayout (by decide) quietRows{len(files)}"
    yield "SourceProgram", public_program(previous, model_module, scan)


def public_program(text_module, model_module, scan):
    return f"""import {text_module}
import {model_module}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
open Lean VastitasKernel ResourceSource VastitasOracle.CertificatePublicSource

theorem scanSource : ExactModelSource.scanFiles sources Source.raw AssemblyText.mayHaveExactHeaders {{}} = .ok {{}} :=
  {scan}

attribute [local irreducible] ExactModelSource.scanFiles in
theorem exactSites (layout : PhysicalSources.Layout)
    (checked : ExactModelSource.scanFiles layout Source.raw AssemblyText.mayHaveExactHeaders {{}} = .ok {{}}) :
    ExactModelSource.check layout Source.raw = .ok () := by
  conv => lhs; whnf
  rw (config := {{transparency := .all}}) [checked]
  simp [pure, Except.pure]

theorem publicSource : (Wire.program wire).isOk = true := by
  have eqn : Wire.requestFields wire = Wire.requestFields Source.headerWire := by with_unfolding_all rfl
  have flat : (Source.raw.root == flatPackageId.source) = true := by decide
  apply program_of_sources (raw := Source.raw) _ Source.identities Source.operators physicalInputs
    (by simp [Wire.mismatchedManifest?, flat])
    (exactSites sources scanSource)
  calc Wire.decodeFields wire = Wire.decodeFields Source.headerWire := by unfold Wire.decodeFields; rw [eqn]
       _ = _ := Source.fields

def sourceObligation : Prop := (Wire.program wire).isOk = true ∧ obligation
end VastitasProof
"""
