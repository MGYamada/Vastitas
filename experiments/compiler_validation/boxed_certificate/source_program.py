"""Spell physical source text and certify the public wire decoder for flat and package inputs."""

from functools import cache

from fast_check import official
import manifest_source
from source_decode import INLINE_PACKAGES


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
# Upper bound on the character set proposed to the kernel for a subtree.
MANIFEST_ALPHABET_LIMIT = 32

# Keep each character witness as one numeral in the export. Lean checks that
# unpacking the numeral spells the literal before using it in a source proof.
UNPACK_CHARS = """def unpackChars (radix : Nat) : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, bits => Char.ofNat (bits % radix) :: unpackChars radix n (bits / radix)"""


def packed_chars(value):
    if value.isascii():
        radix = 256
        bits = int.from_bytes(value.encode("ascii"), "little")
    else:
        radix = 1 << 21
        bits = 0
        for c in reversed(value):
            bits = bits * radix + ord(c)
    return f"(unpackChars {radix} {len(value)} {bits})"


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
            proof = f"leaf (chars := {packed_chars(value)}) (by with_unfolding_all rfl) (by decide)"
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
        if imported == namespace:
            body = UNPACK_CHARS + "\n" + body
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


def manifest_reader(previous, ordinal, text):
    """Bind cursor characters to the same literal tree as the physical manifest."""
    size = len(text.encode())
    if len(text) <= TEXT_CHARS_PER_LEAF:
        if len(text) <= BIND_TEXT_CHARS:
            string, proof = official.lean_string(text), "  rfl"
        else:
            string, proof = string_literal(text), "  simp only [String.toList_append] <;> rfl"
        characters = ", ".join(map(char_literal, text))
        definitions = [
            f"def chars : List Char := [{characters}]",
            "theorem spelling : physical.toList = chars := by", f"  change ({string}).toList = _", proof,
            f"def input := charReader chars {size}",
            "theorem reader : Reader.ofString physical = input := reader_eq physical spelling (by decide)",
        ]
        return previous, definitions, "by decide"

    scope = f"Manifest{ordinal}"
    lines = []
    count = 0

    def record(term, width, alphabet, proof):
        nonlocal count
        name = f"piece{count}"
        count += 1
        if alphabet is None or len(alphabet) > MANIFEST_ALPHABET_LIMIT:
            lines.append(f"def {name} : Piece {width} := {term}")
            return name, width, None
        spelling = "[" + ", ".join(map(char_literal, alphabet)) + "]"
        lines.extend([
            f"def {name}Raw : Piece {width} := {term}",
            f"theorem {name}Alphabet : ∀ c ∈ {name}Raw.chars, c ∈ ({spelling} : List Char) := {proof}",
            f"def {name} : Piece {width} := {name}Raw.withAlphabet {spelling} {name}Alphabet",
        ])
        return name, width, alphabet

    @cache
    def leaf(value):
        characters = ", ".join(map(char_literal, value))
        return record(f"Piece.literal {official.lean_string(value)} [{characters}] rfl rfl", len(value.encode()),
                      tuple(sorted(set(value))), "by decide")

    @cache
    def join(a, b):
        alphabet = None if a[2] is None or b[2] is None else tuple(sorted(set(a[2]).union(b[2])))
        proof = (f"alphabetAppend (a := {a[0]}) (b := {b[0]}) "
                 f"{a[0]}Alphabet {b[0]}Alphabet (by decide) (by decide)")
        return record(f"{a[0]}.append {b[0]}", a[1] + b[1], alphabet, proof)

    def batch():
        return "\n".join([f"import {previous}", "import VastitasOracle.ManifestCursor", "set_option Elab.async false",
                           "set_option maxRecDepth 65536", "set_option maxHeartbeats 8000000",
                           f"namespace VastitasProof.{scope}", "open VastitasOracle.ManifestCursor",
                           *lines, f"end VastitasProof.{scope}", ""])

    # The physical binding uses balanced short literals up to INLINE_TEXT_CHARS,
    # and sized_nodes above that. Use the same tree so physicalPiece is reflexive.
    if len(text) <= INLINE_TEXT_CHARS:
        nodes = [literal_tree(text, leaf, join)]
    else:
        nodes = sized_nodes(text, leaf, join)
    for root in nodes:
        if len(lines) >= TEXT_NODES_PER_MODULE:
            module = f"{scope}Text{count}"
            yield module, batch()
            previous = module
            lines.clear()
    if lines:
        module = f"{scope}Text{count}"
        yield module, batch()
        previous = module
    name, _, _ = root
    definitions = [
        f"theorem physicalPiece : physical = {name}.text := by with_unfolding_all rfl",
        f"theorem extent : physical.utf8ByteSize = {size} := physicalPiece ▸ {name}.byteSize",
        f"def input := {name}.reader",
        f"theorem reader : Reader.ofString physical = input := {name}.reader_eq physical physicalPiece extent",
    ]
    return previous, definitions, "by rw [extent]"


def index_modules(previous, manifest_rows):
    # This search tree only proposes physical row numbers. Covers checks every
    # physical path against the proposal, including paths belonging to no package.
    entries = sorted((int.from_bytes(path + b"\x01", "little"), row) for path, row in manifest_rows.items())
    lines = []

    def build(lo, hi):
        if lo == hi:
            return "none"
        middle = (lo + hi) // 2
        key, row = entries[middle]
        left, right = build(lo, middle), build(middle + 1, hi)
        lines.append(f"def find{middle} (key : Nat) : Option Nat := match compare key 0x{key:x} with "
                     f"| .lt => {left} | .eq => some {row} | .gt => {right}")
        return f"find{middle} key"

    root = build(0, len(entries))
    lines.append("def byPath (owner : String) : Option Nat := "
                 "let key := VastitasOracle.CertificateManifests.key owner; " + root)
    for start in range(0, len(lines), TEXT_NODES_PER_MODULE):
        name = f"ManifestLookup{start}"
        yield name, "\n".join([f"import {previous}", "import VastitasOracle.CertificateManifests",
                               "namespace VastitasProof.ManifestLookup", *lines[start:start + TEXT_NODES_PER_MODULE],
                               "end VastitasProof.ManifestLookup", ""])
        previous = name


def program_modules(files, model_module, manifest_paths, package_paths):
    # Identical file contents share a text proof. File coverage still visits each physical row.
    source_texts = dict.fromkeys(text for path, _, text in files if path not in manifest_paths)
    texts = {text: i for i, text in enumerate(source_texts)}
    previous = model_module
    for previous, body in text_modules(texts):
        yield previous, body
    scan = "singleFlat (by decide) SourceText.sourceQuiet0"
    packages = {path: i for i, path in enumerate(package_paths)}
    manifest_rows = {path: row for row, (path, _, _) in enumerate(files) if path in manifest_paths}
    if manifest_paths:
        for previous, body in index_modules(previous, manifest_rows):
            yield previous, body
    if len(files) > 1:
        condition = "CanSkip Source.raw f" if manifest_paths else "AssemblyText.mayHaveExactHeaders f.text = false"
        step = "sourcePush" if manifest_paths else "quietPush"
        definitions = [f"theorem quietRows0 : ∀ f ∈ expectedFiles0, {condition} := by simp [expectedFiles0]"]
        if manifest_paths:
            definitions.append("theorem fromDisk : (Source.raw.root == flatPackageId.source) = false := by decide")
            definitions.append("theorem manifestRow0 : ManifestIndex.Covers expectedFiles0 ManifestLookup.byPath := "
                               "ManifestIndex.coversEmpty _")
        for row, (path, _, text) in enumerate(files, 1):
            if path in manifest_paths:
                pkg = packages[path]
                last = (f"(manifestCanSkip (pkg := Source.packageResult{pkg}.val) (n := {pkg}) "
                        "fromDisk (by with_unfolding_all rfl) (by with_unfolding_all rfl))")
            else:
                checked = f"SourceText.sourceQuiet{texts[text]}"
                last = f"(Or.inl {checked})" if manifest_paths else checked
            definitions.append(f"theorem quietRows{row} : ∀ f ∈ expectedFiles{row}, {condition} := "
                               f"{step} quietRows{row-1} {last}")
            if manifest_paths:
                side = "right" if path in manifest_rows else "left"
                try:
                    path.decode("utf-8")
                    read_path = "rw [ManifestIndex.fromPath]; "
                except UnicodeDecodeError:
                    read_path = ""
                definitions.append(f"theorem manifestRow{row} : ManifestIndex.Covers expectedFiles{row} "
                                   f"ManifestLookup.byPath := ManifestIndex.coversPush manifestRow{row-1} "
                                   f"(by {side}; {read_path}with_unfolding_all rfl)")
            if row % TEXT_NODES_PER_MODULE == 0 or row == len(files):
                name = f"QuietFiles{row}"
                rows = "\n".join(definitions)
                yield name, f"""import {previous}
import {model_module}
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace VastitasProof
open VastitasKernel VastitasOracle VastitasOracle.CertificatePublicSource
{rows}
end VastitasProof
"""
                previous = name
                definitions.clear()
        rule = "sourceLayout" if manifest_paths else "flatLayout (by decide)"
        scan = f"{rule} quietRows{len(files)}"
    for ordinal, (path, _, text) in enumerate(files, 1):
        if path in manifest_paths:
            previous, reader, budget_proof = yield from manifest_reader(previous, ordinal, text)
            for previous, body in manifest_source.modules(previous, manifest_paths[path], ordinal,
                                                          len(text.encode()), reader, budget_proof):
                yield previous, body
            pkg = packages[path]
            module = f"MatchedManifest{ordinal}"
            yield module, f"""import {previous}
import {model_module}
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace VastitasProof
open VastitasKernel VastitasOracle VastitasOracle.CertificatePublicSource
theorem metadata{pkg} : MetadataMatches sources Source.packageResult{pkg}.val := by
  apply metadataOfRead (text := Manifest{ordinal}.physical)
  · exact ManifestIndex.coveredText (file := Manifest{ordinal}.file) manifestRow{len(files)}
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
  · exact Manifest{ordinal}.parsed
end VastitasProof
"""
            previous = module
    yield "SourceProgram", public_program(previous, model_module, scan, len(packages))


def public_program(text_module, model_module, scan, package_count):
    header_proof = "sameHeader" if package_count > INLINE_PACKAGES else "by with_unfolding_all rfl"
    if package_count:
        cons = "\n".join(f"  refine List.forall_mem_cons.mpr ⟨metadata{i}, ?_⟩" for i in range(package_count))
        metadata = f"""theorem checkedMetadata : Wire.mismatchedManifest? sources Source.raw = none := by
  apply allManifests
{cons}
  simp"""
    else:
        metadata = """theorem checkedMetadata : Wire.mismatchedManifest? sources Source.raw = none := by
  have flat : (Source.raw.root == flatPackageId.source) = true := by decide
  simp [Wire.mismatchedManifest?, flat]"""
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

{metadata}

theorem sourceHeader : Wire.requestFields wire = Wire.requestFields Source.headerWire := {header_proof}

theorem publicSource : (Wire.program wire).isOk = true := by
  apply program_of_sources (raw := Source.raw) _ Source.identities Source.operators physicalInputs
    checkedMetadata (exactSites sources scanSource)
  calc Wire.decodeFields wire = Wire.decodeFields Source.headerWire := by unfold Wire.decodeFields; rw [sourceHeader]
       _ = _ := Source.fields

def sourceObligation : Prop := (Wire.program wire).isOk = true ∧ obligation
end VastitasProof
"""
