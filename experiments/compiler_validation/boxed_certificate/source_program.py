"""Spell physical source text and certify the public wire decoder for flat and package inputs."""

from functools import cache
import json

from fast_check import official, require, unique_fields
import manifest_source
from source_decode import INLINE_PACKAGES


BIND_TEXT_CHARS = 40
LITERAL_LEAF_CHARS = 24


TRIGGERS = ("resource", "indexed")
WINDOW = max(map(len, TRIGGERS))
# The kernel checks the scan of each text with a trigger in segments. A
# segment spans at most this many bytes of text and module path names. A
# scan step reads one token with the comments and whitespace before it, and
# a string or a resource function is one step, so a longer step is outside
# the certified fragment (#1062).
SCAN_SEGMENT_BYTES = 8192
# The scan reads a text through chunks of at most this many bytes, so the
# cost of a peek does not grow with the text.
SCAN_CHUNK_BYTES = 1024
# The kernel's work and replay memory grow with the scanned bytes of the
# whole program, so the texts with a trigger share one budget (#1038).
SCANNED_BYTES = 24576


def quiet(text):
    """Whether the text contains no scan trigger, so its pieces prove the scan unnecessary."""
    return all(word not in text for word in TRIGGERS)


# The statement kinds of the wire that put a realization into the request of
# `ExactModelSource.check`, and the declaration kind of an exact one.
REQUEST_KINDS = ("exact_geometry", "realization", "affine_realization")


def has_request(wire):
    """Whether the wire program holds an exact declaration or a realization
    statement. Then the request of `ExactModelSource.check` is not empty, and
    the package walk scans every source text with it."""
    if type(wire) is dict:
        return wire.get("kind") in REQUEST_KINDS or any(has_request(value) for value in wire.values())
    if type(wire) is list:
        return any(has_request(value) for value in wire)
    return False


def check_source_texts(texts, manifest=False, request=False):
    """The physical source texts outside the manifests share the scan budget.
    With a request the kernel scans every text with it, and only package
    programs are in the certified fragment."""
    require(not request or manifest,
            "public source proof scans exact declarations and realizations only in package programs")
    scanned = sum(len(text.encode()) for text in texts if request or not quiet(text))
    require(scanned <= SCANNED_BYTES,
            f"public source proof scans at most {SCANNED_BYTES} bytes of texts with the resource or "
            "indexed triggers, or of all texts of a program with exact declarations or realizations")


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


def chars_literal(value):
    return "[" + ", ".join(map(char_literal, value)) + "]"


def quiet_name(text, index):
    scope = "" if len(text) > INLINE_TEXT_CHARS else "SourceText."
    return f"{scope}sourceQuiet{index}"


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
    """Check the source texts whose physical bindings do not carry extent proofs."""
    namespace = "VastitasOracle.CertificatePublicSource"
    leaves, joins = {}, {}
    pending = []

    def record(key, table, term, proof, first, last):
        name = f"piece{len(leaves) + len(joins)}"
        pending.append(f"def {name} : String := {term}\n"
                       f"theorem {name}Checked : Checked {name} {chars_literal(first)} {chars_literal(last[::-1])} := {proof}")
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

    for text, ordinal in texts.items():
        if len(text) > INLINE_TEXT_CHARS:
            continue
        if len(text) <= BIND_TEXT_CHARS:
            root = leaf(text)
        else:
            root = literal_tree(text, leaf, join)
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
        return previous, definitions, "by decide", string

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
    return previous, definitions, "by rw [extent]", f"{name}.text"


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


def slot_numeral(value):
    """The hexadecimal numeral of `slots chars 0`: slot `p`, the 21 bits from bit `21 * p`, holds one plus the
    code point of the character that starts at byte `p`."""
    bits = 0
    for c in reversed(value):
        bits = (bits << (21 * len(c.encode()))) | (ord(c) + 1)
    return f"0x{bits:x}"


def scanned_reader(text):
    """The physical binding of a scanned text and the definitions of its slot tree reader.

    The binding has the shape of the text's own binding, and each leaf literal spells a character list. The
    spellings and a checked slot tree join along the same tree, so no declaration spells or encodes the whole
    text at once. A slot leaf covers a binding subtree of at most TEXT_CHARS_PER_LEAF characters and holds
    the slots of its characters from byte 0, so the kernel checks it alone, and equal subtrees share one
    check. The reader peeks through a tree of chunks: each subtree of at most SCAN_CHUNK_BYTES bytes is read
    through its numeral, which the kernel assembles from the checked leaves and which no declaration writes
    out, and a larger one through its halves. A peek then costs the same in a text of any size."""
    lines = []
    leaves = {}

    def leaf(part):
        if part not in leaves:
            index = len(leaves)
            literal = official.lean_string(part)
            lines.extend([f"def chars{index} : List Char := [{', '.join(map(char_literal, part))}]",
                          f"theorem spell{index} : {literal} = String.ofList chars{index} := by with_unfolding_all rfl"])
            leaves[part] = literal, f"chars{index}", f"spell{index}", part, None
        return leaves[part]

    def join(a, b):
        return f"({a[0]} ++ {b[0]})", f"({a[1]} ++ {b[1]})", f"(spelledAppend {a[2]} {b[2]})", a[3] + b[3], (a, b)

    if len(text) > INLINE_TEXT_CHARS:
        for root in sized_nodes(text, leaf, join):
            pass
    else:
        root = literal_tree(text, leaf, join)
    trees = {}

    def slot(node):
        _, chars, _, part, children = node
        if chars not in trees:
            size = len(part.encode())
            if children is None or len(part) <= TEXT_CHARS_PER_LEAF:
                definition, proof = f".leaf {slot_numeral(part)} {size}", ".check (by decide +kernel)"
            else:
                (left, left_holds, left_size), (right, right_holds, _) = map(slot, children)
                definition = f".node {left} {left_size} {right} {size}"
                proof = f".node {left_holds} {right_holds} rfl rfl"
            index = len(trees)
            lines.extend([f"def tree{index} : SlotTree := {definition}",
                          f"theorem holds{index} : tree{index}.Spells {chars} := {proof}"])
            trees[chars] = f"tree{index}", f"holds{index}", size
        return trees[chars]

    reads = {}

    def reading(node):
        """The reading tree of a node whose slot tree is checked, and its proof: a chunk through its
        numeral, or a node over the reading trees of its halves."""
        _, chars, _, part, children = node
        if chars not in reads:
            tree, holds, size = trees[chars]
            if children is not None and size > SCAN_CHUNK_BYTES:
                (left, left_holds), (right, right_holds) = map(reading, children)
                index = len(reads)
                lines.extend([f"def read{index} : SlotTree := .node {left} {len(children[0][3].encode())} {right} {size}",
                              f"theorem readHolds{index} : read{index}.Spells {chars} := "
                              f".node {left_holds} {right_holds} rfl rfl"])
                reads[chars] = f"read{index}", f"readHolds{index}"
            else:
                reads[chars] = f"(.leaf {tree}.numeral {size})", f"{holds}.collapse"
        return reads[chars]

    binding, chars, spelling, _, _ = root
    slot(root)
    read, holds = reading(root)
    lines.extend([
        f"def chars : List Char := {chars}",
        f"theorem spelling : physical = String.ofList chars := {spelling}",
        f"def input := treeReader chars {read}",
        f"theorem reader : Reader.ofString physical = input := treeReader_eq physical spelling {holds}",
    ])
    return binding, lines


# The places of the exact-declaration scan (`AssemblyText.Place`).
SCAN_PLACES = ("declaration", "afterPub", "modKeyword", "modName", "other")
SCAN_FIELDS = {"steps", "pos", "line", "column", "scope", "path"}


def scan_path(value, size):
    """A trace module path as a Lean `List String`, and the bytes of its
    names, which the kernel compares at the boundary."""
    require(type(value) is list and len(value) <= size
            and all(type(name) is str and len(name.encode()) <= size for name in value), "invalid scan path")
    return "[" + ", ".join(map(official.lean_string, value)) + "]", sum(len(name.encode()) for name in value)


def scan_segment(size, path):
    """The kernel's work for a segment grows with its bytes and with the module
    path at its start, at most `SCAN_SEGMENT_BYTES` together."""
    require(size + path <= SCAN_SEGMENT_BYTES,
            f"public source proof scans at most {SCAN_SEGMENT_BYTES} bytes in one segment of a text with the "
            "resource or indexed triggers")


def scan_boundary(row, pos, size):
    """The state that a scan trace row proposes after a segment that starts at
    byte `pos` of a text of `size` bytes, as a Lean `Boundary`, with its byte
    position and the bytes of its module path."""
    stop, line_number, column, scope = row["pos"], row["line"], row["column"], row["scope"]
    require(type(stop) is int and pos < stop <= size, "invalid scan position")
    require(all(type(n) is int and 1 <= n <= size + 1 for n in (line_number, column)), "invalid scan line")
    require(type(scope) is list and len(scope) == 7 and scope[4] in SCAN_PLACES
            and all(type(n) is int and 0 <= n <= size for i, n in enumerate(scope) if i != 4),
            "invalid scan scope")
    path, path_bytes = scan_path(row["path"], size)
    modules, braces, parens, brackets, place, edit_depth, events = scope
    return (stop, f"⟨⟨⟨{stop}⟩, {line_number}, {column}⟩, "
                  f"⟨{modules}, {braces}, {parens}, {brackets}, .{place}, {edit_depth}, {events}⟩, {path}⟩", path_bytes)


def scan_segments(trace_path, size):
    """The checked segments of the empty-request scan of a text of `size` bytes.

    The untrusted trace proposes the state after each segment without its
    request, and the steps of each segment. The kernel checks each segment with
    one evaluation of `reaches` from the previous boundary, and the last one
    with `finishes`; the chain `ends0` needs no more steps than the public scan's
    fuel."""
    lines = ["abbrev boundary0 : Boundary := .initial"]
    counts, pos, total, start_path = [], 0, 0, 0
    with trace_path.open() as proposals:
        for line in proposals:
            row = json.loads(line, object_pairs_hook=unique_fields)
            require(type(row) is dict, "invalid scan trace row")
            steps = row.get("steps")
            require(type(steps) is int and 1 <= steps <= size + 1 - total, "invalid scan segment steps")
            total += steps
            counts.append(steps)
            if set(row) == {"steps", "done"}:
                require(row["done"] is True and not proposals.readline(), "scan trace must end with its last segment")
                scan_segment(size - pos, start_path)
                break
            require(set(row) == SCAN_FIELDS, "unexpected scan trace field")
            stop, boundary, path_bytes = scan_boundary(row, pos, size)
            scan_segment(stop - pos, start_path)
            index = len(counts)
            lines.append(f"def boundary{index} : Boundary := {boundary}")
            lines.append(f"theorem segment{index - 1} : reaches file {steps} boundary{index - 1}.state boundary{index} "
                         "= true := by decide +kernel")
            pos, start_path = stop, path_bytes
        else:
            raise ValueError("incomplete scan trace")
    last = len(counts) - 1
    lines.append(f"theorem last : finishes file {counts[last]} boundary{last}.state = true := by decide +kernel")
    lines.append(f"theorem ends{last} : Ends file {counts[last]} boundary{last} := Ends.finish last")
    rest = counts[last]
    for index in range(last - 1, -1, -1):
        rest += counts[index]
        lines.append(f"theorem ends{index} : Ends file {rest} boundary{index} := Ends.step segment{index} ends{index + 1}")
    return lines


def scanned_file(previous, row, offset, text, trace):
    """The kernel scans a source text with a trigger, in segments that `trace`
    proposes, through the slot tree reader of its characters.

    `skip` holds for every file at this offset whose text the row proves equal to
    the binding, so no module looks a row up by its index."""
    scope = f"Scan{row}"
    binding, reader = scanned_reader(text)
    lines = "\n".join([*reader, f"abbrev file : SourceText.File := ⟨input, {offset}⟩",
                       *scan_segments(trace, len(text.encode()))])
    yield scope, f"""import {previous}
import VastitasOracle.CertificatePublicSource
import VastitasOracle.ManifestCursor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.{scope}
open VastitasKernel VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor VastitasOracle.CertificatePublicSource
open VastitasOracle.ScanSegments
abbrev physical : String := {binding}
{lines}
theorem skip {{p : ResourceSource.Program}} {{path : ByteArray}} {{text : String}} (same : text = physical) :
    CanSkip p ⟨path, {offset}, text⟩ := by
  subst same
  exact segmentedCanSkip reader ends0 (by decide +kernel)
end VastitasProof.{scope}
"""
    return scope


# The fields of a source file row of a request trace.
REQUEST_FIELDS = {"after", "before", "entry", "external", "path", "pkg", "scan"}
# The fields of a segment boundary of a request trace.
REQUEST_SEGMENT_FIELDS = {"calls", "column", "headers", "line", "path", "pos", "pushed", "scope", "steps"}


def request_keys(value, table, extent):
    """The request keys that a table no longer holds, increasing offsets
    within the layout, as the Lean table."""
    require(type(value) is list, "invalid request keys")
    least = 0
    for key in value:
        require(type(key) is int and least <= key <= extent, "invalid request keys")
        least = key + 1
    return f"eraseAll {table} [{', '.join(map(str, value))}]"


def request_tables(value, extent):
    """Both tables of a trace field, as Lean tables."""
    require(type(value) is dict and len(value) == 2 and "headers" in value and "calls" in value,
            "invalid request tables")
    return request_keys(value["headers"], "headers", extent), request_keys(value["calls"], "calls", extent)


def pushed_modules(value, prefix, size):
    """The external module paths of a trace field, each as a Lean
    `List String`. The kernel pushes the module path `prefix` of the scanned
    file, which the row bounds, followed by the enclosing inline modules and
    the declared module, names of the file's text of `size` bytes. Each path
    keeps `prefix` and adds one to `size` names of at most `size` bytes in
    all, and a text of `size` bytes declares at most `size` modules."""
    require(type(value) is list and len(value) <= size, "invalid external modules")
    spelled = []
    for path in value:
        require(type(path) is list and len(path) > len(prefix) and path[:len(prefix)] == prefix,
                "invalid external modules")
        _, declared = scan_path(path[len(prefix):], size)
        require(declared <= size, "invalid external modules")
        # Both parts are bounded, so the whole path needs no further one.
        spelled.append(scan_path(path, float("inf"))[0])
    return spelled


def request_module(previous, row, offset, text, fields, extent):
    """The kernel scans the text of source file `row` (from 1) with the request
    tables of the package walk, in the segments that the trace row `fields`
    proposes, through the slot tree reader of its characters. The module
    `Scan{row}`, after `previous`, whose `holds` proves the scan of the walk's
    file `row - 1` for every file at its offset whose text the row proves
    equal to `physical`."""
    size = len(text.encode())
    pkg = fields["pkg"]
    require(type(pkg) is str and len(pkg.encode()) <= size + extent, "invalid request package")
    path, _ = scan_path(fields["path"], size + extent)
    entry = fields["entry"]
    require(type(entry) is bool, "invalid request entry")
    external = pushed_modules(fields["external"], fields["path"], size)
    before_headers, before_calls = request_tables(fields["before"], extent)
    after_headers, after_calls = request_tables(fields["after"], extent)
    scan = fields["scan"]
    require(type(scan) is dict and len(scan) == 2 and type(scan.get("segments")) is list, "invalid request scan")
    last = scan.get("last")
    require(type(last) is dict and len(last) == 2, "invalid request scan")
    index = row - 1
    binding, lines = scanned_reader(text)
    lines.extend([
        f"abbrev file : SourceText.File := ⟨input, {offset}⟩",
        "abbrev headers : AssemblyText.OffsetTable AssemblyText.ExactHeader := Source.request.val.headers",
        "abbrev calls : AssemblyText.OffsetTable AssemblyText.RealizationCall := Source.request.val.calls",
        f"def row : FileScan := ⟨{official.lean_string(pkg)}, {path}, {str(entry).lower()}, {before_headers}, "
        f"{before_calls}, #[{', '.join(external)}], {after_headers}, {after_calls}⟩",
        f"abbrev base : AssemblyText.SourceChecks := row.input {index}",
        "abbrev mark0 : Mark := row.start",
    ])
    # The steps and pushed modules of each segment.
    counts, pos, total = [], 0, 0
    start_path = sum(len(name.encode()) for name in fields["path"])
    for segment in scan["segments"]:
        require(type(segment) is dict, "invalid request segment")
        require(set(segment) == REQUEST_SEGMENT_FIELDS, "unexpected request segment field")
        steps = segment["steps"]
        require(type(steps) is int and 1 <= steps <= size + 1 - total, "invalid scan segment steps")
        total += steps
        stop, boundary, path_bytes = scan_boundary(segment, pos, size)
        scan_segment(stop - pos, start_path)
        headers = request_keys(segment["headers"], "headers", extent)
        calls = request_keys(segment["calls"], "calls", extent)
        pushed = pushed_modules(segment["pushed"], fields["path"], size)
        mark = len(counts) + 1
        lines.append(f"def mark{mark} : Mark := ⟨{boundary}, {headers}, {calls}⟩")
        lines.append(f"theorem segment{mark - 1} : reaches file row.pkg {steps} (mark{mark - 1}.state base) "
                     f"mark{mark} [{', '.join(pushed)}] = true := by decide +kernel")
        counts.append((steps, pushed))
        pos, start_path = stop, path_bytes
    steps = last.get("steps")
    require(type(steps) is int and 1 <= steps <= size + 1 - total, "invalid scan segment steps")
    require("pushed" in last, "invalid request scan")
    tail = pushed_modules(last["pushed"], fields["path"], size)
    scan_segment(size - pos, start_path)
    final = len(counts)
    lines.append(f"theorem last : finishes file row.pkg row.headersAfter row.callsAfter {steps} "
                 f"(mark{final}.state base) [{', '.join(tail)}] = true := by decide +kernel")
    lines.append(f"theorem ends{final} : Scans file row.pkg base {steps} mark{final} [{', '.join(tail)}] "
                 "row.headersAfter row.callsAfter := Scans.finish rfl last")
    # The modules pushed from each segment to the end of the scan.
    rest = steps
    for mark in range(final - 1, -1, -1):
        steps, pushed = counts[mark]
        rest += steps
        tail = pushed + tail
        lines.append(f"theorem ends{mark} : Scans file row.pkg base {rest} mark{mark} [{', '.join(tail)}] "
                     f"row.headersAfter row.callsAfter := Scans.step rfl segment{mark} ends{mark + 1} rfl")
    scope = f"Scan{row}"
    body = "\n".join(lines)
    return scope, f"""import {previous}
import VastitasOracle.CertificatePublicSource
import VastitasOracle.ScanRequests
import VastitasOracle.ManifestCursor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.{scope}
open VastitasKernel VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor VastitasOracle.ScanRequests
abbrev physical : String := {binding}
{body}
theorem holds {{path : ByteArray}} {{text : String}} (same : text = physical) :
    row.Holds ⟨path, {offset}, text⟩ {index} := by
  subst same
  exact FileScan.holds reader ends0 (by decide +kernel) rfl
end VastitasProof.{scope}
"""


def request_scans(previous, files, manifest_paths, trace_path):
    """Emits `SourceRequest`, whose `request` the kernel decodes from the
    program, and for each physical source file `Scan{row}`, whose `holds`
    proves its scan with that request in the package walk from the segments
    that the trace proposes. Returns the last module and the `AllHold` proof of
    the walk in file order."""
    yield "SourceRequest", f"""import {previous}
import VastitasOracle.KernelDecode
import VastitasOracle.ScanRequests
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.Source
open VastitasKernel
def request : {{r : ExactModelSource.Request // ExactModelSource.request raw = .ok r}} :=
  kernel_decode% (ExactModelSource.request raw)
end VastitasProof.Source
"""
    previous = "SourceRequest"
    # Request keys are byte offsets of the layout.
    extent = max(offset + len(text.encode()) for _, offset, text in files)
    walk = []
    with trace_path.open() as proposals:
        for row, (path, offset, text) in enumerate(files, 1):
            line = proposals.readline()
            require(line, "invalid request trace row")
            fields = json.loads(line, object_pairs_hook=unique_fields)
            require(type(fields) is dict, "invalid request trace row")
            if path in manifest_paths:
                require(set(fields) == {"manifest"} and fields["manifest"] is True,
                        "request trace differs from the package manifests")
                walk.append(None)
                continue
            require(set(fields) == REQUEST_FIELDS, "unexpected request trace field")
            previous, body = request_module(previous, row, offset, text, fields, extent)
            yield previous, body
            walk.append(row)
        require(not proposals.readline(), "request trace must end with the last physical file")
    term = "(.nil _)"
    for row in reversed(walk):
        term = f"(.manifest {term})" if row is None else f"(.source (Scan{row}.holds (by with_unfolding_all rfl)) {term})"
    return previous, term


def program_modules(files, model_module, manifest_paths, scan_traces, request_trace, package_paths, texts):
    """`request_trace` is the trace of the package walk of a program with exact
    declarations or realizations, which then has no `scan_traces`."""
    previous = model_module
    # Texts with a trigger are scanned by the kernel in their own modules. The
    # package walk of a request scans every text, so no row needs a checked
    # quiet text.
    if request_trace is None:
        for previous, body in text_modules({text: ordinal for text, ordinal in texts.items() if quiet(text)}):
            yield previous, body
    scan = f"singleFlat (by decide) {quiet_name(files[0][2], 0)}"
    packages = {path: i for i, path in enumerate(package_paths)}
    manifest_rows = {path: row for row, (path, _, _) in enumerate(files) if path in manifest_paths}
    if manifest_paths:
        for previous, body in index_modules(previous, manifest_rows):
            yield previous, body
    scanned = [row for row, (path, _, text) in enumerate(files, 1)
               if request_trace is None and path not in manifest_paths and not quiet(text)]
    require(set(scan_traces) == {files[row - 1][0] for row in scanned}, "scan traces differ from the scanned texts")
    for row in scanned:
        path, offset, text = files[row - 1]
        previous = yield from scanned_file(previous, row, offset, text, scan_traces[path])
    if scanned and len(files) == 1:
        scan = "singleSkip (Scan1.skip (by with_unfolding_all rfl))"
    walk = None
    if request_trace is not None:
        require(manifest_paths, "public source proof scans exact declarations and realizations only in package programs")
        previous, walk = yield from request_scans(previous, files, manifest_paths, request_trace)
    # Rows with a manifest or a scanned text use CanSkip; otherwise every row is quiet.
    skips = bool(manifest_paths or scanned)
    if len(files) > 1:
        condition = "CanSkip Source.raw f" if skips else "AssemblyText.mayHaveExactHeaders f.text = false"
        step = "sourcePush" if skips else "quietPush"
        # The package walk of a request replaces the quiet rows.
        definitions = [] if walk else [f"theorem quietRows0 : ∀ f ∈ expectedFiles0, {condition} := by simp [expectedFiles0]"]
        if manifest_paths:
            definitions.append("theorem fromDisk : (Source.raw.root == flatPackageId.source) = false := by decide")
            definitions.append("theorem manifestRow0 : ManifestIndex.Covers expectedFiles0 ManifestLookup.byPath := "
                               "ManifestIndex.coversEmpty _")
        for row, (path, _, text) in enumerate(files, 1):
            if path in manifest_paths:
                pkg = packages[path]
                last = (f"(manifestCanSkip (pkg := Source.packageResult{pkg}.val) (n := {pkg}) "
                        "fromDisk (by with_unfolding_all rfl) (by with_unfolding_all rfl))")
            elif not quiet(text):
                last = f"(Scan{row}.skip (by with_unfolding_all rfl))"
            else:
                checked = quiet_name(text, texts[text])
                last = f"(Or.inl {checked})" if skips else checked
            if not walk:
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
        rule = "sourceLayout" if skips else "flatLayout (by decide)"
        scan = f"{rule} quietRows{len(files)}"
    for ordinal, (path, _, text) in enumerate(files, 1):
        if path in manifest_paths:
            previous, reader, budget_proof, _ = yield from manifest_reader(previous, ordinal, text)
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
    sites = ("walk", walk) if walk else ("scan", scan)
    yield "SourceProgram", public_program(previous, model_module, sites, len(packages))


def public_program(text_module, model_module, sites, package_count):
    """`sites` is `("scan", proof)` with the proof of the scan of the empty
    request, or `("walk", proof)` with the `AllHold` proof of the package walk
    of a nonempty request."""
    kind, proof = sites
    if kind == "scan":
        sites = f"""theorem scanSource : ExactModelSource.scanFiles sources Source.raw AssemblyText.mayHaveExactHeaders {{}} = .ok {{}} :=
  {proof}

attribute [local irreducible] ExactModelSource.scanFiles in
theorem exactSites (layout : PhysicalSources.Layout)
    (checked : ExactModelSource.scanFiles layout Source.raw AssemblyText.mayHaveExactHeaders {{}} = .ok {{}}) :
    ExactModelSource.check layout Source.raw = .ok () := by
  conv => lhs; whnf
  rw (config := {{transparency := .all}}) [checked]
  simp [pure, Except.pure]"""
        checked = "(exactSites sources scanSource)"
    else:
        sites = f"""theorem exactSites : ExactModelSource.check sources Source.raw = .ok () :=
  VastitasOracle.ScanRequests.check_of_replay Source.request.property (by decide +kernel) fromDisk
    {proof}
    (by decide +kernel)"""
        checked = "exactSites"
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

{sites}

{metadata}

theorem sourceHeader : Wire.requestFields wire = Wire.requestFields Source.headerWire := {header_proof}

theorem publicSource : (Wire.program wire).isOk = true := by
  apply program_of_sources (raw := Source.raw) _ Source.identities Source.operators physicalInputs
    checkedMetadata {checked}
  calc Wire.decodeFields wire = Wire.decodeFields Source.headerWire := by unfold Wire.decodeFields; rw [sourceHeader]
       _ = _ := Source.fields

def sourceObligation : Prop := (Wire.program wire).isOk = true ∧ obligation
end VastitasProof
"""
