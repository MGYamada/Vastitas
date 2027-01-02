#!/usr/bin/env python3
"""Guard the reviewed #750 constructor ledger against the closed #751 registry.

An admitted row records a checked mapping with its fixtures; it admits no
program, and `--require-complete` still rejects every pending row.

The finite source inventory intentionally includes payload records, diagnostic
variants and old Core forms: no constructor in those files is silently omitted.
The scanner accepts the repository's explicit, column-zero Lean declarations.
Unsupported declaration syntax fails closed; Lean remains the language checker.
Use --inventory to obtain a fresh *pending* candidate, then review its diff.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from check_boundaries import lean_imports

ROOT = Path(__file__).resolve().parents[1]
LEDGER = "config/midir-coverage.json"
REGISTRY = "config/midir-registry.json"
CORPUS = "examples/corpus.toml"
# Adding a source here is a reviewable scope change, never a wildcard admission.
SOURCE_NAMES = (
    "BinaryFloat", "Core", "IOFault", "Indexed", "IndexedCore", "FiniteSort", "FiniteLookup", "FiniteLookupLayout", "Storage", "StorageLayout", "StorageCodegen",
    "StorageDiagonalData", "StorageTensorLayout", "StorageFunctionSyntax",
    "StorageNumerical", "StorageRealization", "StorageOwnedPackages", "StorageFunctionReceipts", "StorageFunctionContext",
    "NumericalCoverage", "StorageShapeExpr", "StorageShapes",
    "StorageShapeNumerical", "StorageShapeFunctions", "StorageValueFlow",
    "TensorNumerical", "TensorNetwork", "TensorTree", "AffineRealizationProfile", "ResourceSource", "MidIR/IR",
    # The physical storage calls of `invoke`, the nominal operations of storage effects
    # and the actions on storage with run-time extents.
    "MidIR/StorageCall", "MidIR/StorageNominal", "MidIR/StorageShaped",
)
SOURCES = tuple(f"lean-kernel/VastitasKernel/{name}.lean" for name in SOURCE_NAMES)
NAME = r"(?:[A-Za-z_][A-Za-z_0-9']*|«[^»\n]+»)(?:\.(?:[A-Za-z_][A-Za-z_0-9']*|«[^»\n]+»))*"
DECL = re.compile(rf"^(?:private\s+)?(?P<kind>inductive|structure)\s+(?P<name>{NAME})(?=\s|$)")
SCOPE = re.compile(rf"^(namespace|section|mutual|end)(?:\s+({NAME}))?\s*$")
HASH = re.compile(r"[0-9a-f]{64}\Z")
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z")


LITERAL_THEOREM = "VastitasOracle.MidIR.literal_constructor_coverage"
FINITE_TAG_THEOREM = "VastitasOracle.MidIR.finite_tag_constructor_coverage"
LOOKUP_THEOREM = "VastitasOracle.MidIR.finite_lookup_constructor_coverage"
STATIC_CALL_THEOREM = "VastitasOracle.MidIR.static_call_constructor_coverage"
PRIMITIVE_ORIGIN = "VastitasKernel.Indexed.Core.Term.primitive"
PRIMITIVE_THEOREM = "VastitasOracle.MidIR.primitive_constructor_coverage"
# A constructor of the checked storage path is admitted with the opcode of the
# storage effects and the whole-program correspondence of every accepted storage
# program, once the census of an accepted fixture shows it (tests/midir_coverage.lean).
STORAGE_OPCODE = "midir.storage.statement.v1"
STORAGE_THEOREM = "VastitasOracle.ResourceProgram.correspondence"
# A constructor of storage with run-time extents takes the opcode of the actions
# on it and the theorem on the run of every accepted storage program.
SHAPED_OPCODE = "midir.storage.shaped.v1"
SHAPED_THEOREM = "VastitasOracle.ResourceProgram.source_run"
STORAGE_PATHS = {STORAGE_OPCODE: STORAGE_THEOREM, SHAPED_OPCODE: SHAPED_THEOREM}
STATIC_CALL_ORIGIN = "VastitasKernel.Indexed.Core.Term.call"
CONVERSION_ORIGIN = "VastitasKernel.Indexed.Core.Term.natToInt"
CONVERSION_THEOREM = "VastitasOracle.MidIR.nat_to_int_constructor_coverage"
# Each entry names the alternatives for one Core operator. Equality can fold
# to a constant, and mixed operand signatures occur only for division.
BINARY_OPERATOR_OPCODES = {
    "complex": ["midir.f32_complex.v1", "midir.f64_complex.v1"],
    "add": ["midir.nat_add.v1", "midir.int_add.v1", "midir.f32_add.v1", "midir.f64_add.v1"],
    "sub": ["midir.nat_sub.v1", "midir.int_sub.v1", "midir.f32_sub.v1", "midir.f64_sub.v1"],
    "mul": ["midir.nat_mul.v1", "midir.int_mul.v1", "midir.f32_mul.v1", "midir.f64_mul.v1"],
    "div": ["midir.nat_div.v1", "midir.int_div.v1", "midir.nat_int_div.v1", "midir.int_nat_div.v1",
            "midir.f32_div.v1", "midir.f64_div.v1"],
    "eq": ["midir.bool.const.v1", "midir.exact.eq.v1"],
    "ne": ["midir.bool.const.v1", "midir.exact.ne.v1"],
    "lt": "midir.exact.lt.v1", "le": "midir.exact.le.v1",
    "gt": "midir.exact.gt.v1", "ge": "midir.exact.ge.v1",
    "and": "midir.bool.and.v1", "or": "midir.bool.or.v1",
    "push": "midir.vec_push.v1", "item": "midir.vec_get.v1",
    "boundary": "midir.text_boundary.v1",
}
# The steps on an IO error: one for each constructor, the tag and one for each part.
FAULT_PARTS = ("invalid_utf8", "read_fault", "write_fault", "os", "kind")
FAULT_STEPS = ("unexpected_eof", "invalid_utf8", "invalid_integer", "out_of_range", "read_fault", "write_fault",
               "os", "kind", "tag", *(f"get_{part}" for part in FAULT_PARTS))
EXACT_MAPPINGS = {
    **{f"VastitasKernel.BinaryOp.{op}": (f"binary {op}", opcode, "VastitasOracle.MidIR.binary_operator_coverage")
       for op, opcode in BINARY_OPERATOR_OPCODES.items()},
    "VastitasKernel.Indexed.Core.Term.binary": (
        "binary operator", [
        "midir.bool.const.v1", "midir.bool.and.v1", "midir.bool.or.v1",
        "midir.exact.eq.v1", "midir.exact.ne.v1", "midir.exact.lt.v1",
        "midir.exact.le.v1", "midir.exact.gt.v1", "midir.exact.ge.v1",
        "midir.nat_add.v1", "midir.nat_sub.v1", "midir.nat_mul.v1",
        "midir.nat_div.v1", "midir.int_add.v1", "midir.int_sub.v1",
        "midir.int_mul.v1", "midir.int_div.v1", "midir.nat_int_div.v1",
        "midir.int_nat_div.v1",
        *(f"midir.{width}_{op}.v1" for width in ("f32", "f64") for op in ("add", "sub", "mul", "div")),
        *BINARY_OPERATOR_OPCODES["complex"], "midir.vec_push.v1", "midir.vec_get.v1", "midir.text_boundary.v1"],
        "VastitasOracle.MidIR.binary_constructor_coverage"),
    "VastitasKernel.Indexed.Core.Term.unary": (
        "unary operator", ["midir.bool.not.v1", "midir.int_neg.v1", "midir.int.const.v1",
                           "midir.f32_neg.v1", "midir.f64_neg.v1",
                           *(f"midir.{width}_{op}.v1" for width in ("f32", "f64")
                             for op in ("of_int", "floor_int", "abs", "real_part", "imag_part")),
                           *(f"midir.option_{step}.v1" for step in ("none", "some", "is_some", "get")),
                           "midir.vec_new.v1", "midir.vec_len.v1",
                           "midir.nat.const.v1", "midir.nat_to_int.v1",
                           *(f"midir.result_{step}.v1" for step in ("ok", "err", "is_ok", "get_ok", "get_err")),
                           *(f"midir.fault_{name}.v1" for name in FAULT_STEPS),
                           # A string literal and the two numbers of a string.
                           "midir.text.const.v1", "midir.text_bytes.v1", "midir.text_scalars.v1"],
        "VastitasOracle.MidIR.unary_constructor_coverage"),
    "VastitasKernel.Indexed.Core.Term.real": (
        "represented literal", ["midir.f32.const.v1", "midir.f64.const.v1"],
        "VastitasOracle.MidIR.real_literal_constructor_coverage"),
    "VastitasKernel.Indexed.Core.Term.pair": (
        "homogeneous pair", ["midir.nat_pair.v1", "midir.int_pair.v1"],
        "VastitasOracle.MidIR.pair_constructor_coverage"),
    "VastitasKernel.Indexed.Core.Term.project": (
        "pair projection", ["midir.nat_pair_first.v1", "midir.nat_pair_second.v1",
                            "midir.int_pair_first.v1", "midir.int_pair_second.v1"],
        "VastitasOracle.MidIR.projection_constructor_coverage"),
    STATIC_CALL_ORIGIN: (
        "static call", ["midir.static.call.v1", "midir.static.call.objects.v1"], STATIC_CALL_THEOREM),
    # An annotation of the type of its value forwards the value and has no instruction.
    "VastitasKernel.Indexed.Core.Term.ascribe": (
        "ascription", "midir.object.view.v1", "VastitasOracle.MidIR.ascription_constructor_coverage"),
    PRIMITIVE_ORIGIN: ("indexed primitive", "midir.indexed.primitive.v1", PRIMITIVE_THEOREM),
    "VastitasKernel.Indexed.Core.Term.pack": (
        "package construction", "midir.package.pack.v1", "VastitasOracle.MidIR.pack_constructor_coverage"),
    "VastitasKernel.Indexed.Core.Term.unpack": (
        "package opening", ["midir.package.field.v1", "midir.package.witness.v1"],
        "VastitasOracle.MidIR.unpack_constructor_coverage"),
    CONVERSION_ORIGIN: ("Nat-to-Int conversion", "midir.nat_to_int.v1", CONVERSION_THEOREM),
    **{
        "VastitasKernel.Storage.Native.Instruction." + constructor: (
            constructor, "midir.storage." + symbol + ".v1", "VastitasOracle.ResourceProgram." + theorem)
        for constructor, symbol, theorem in [
            ("allocate", "allocate", "allocate_operands"),
            ("drop", "drop", "drop_operands"),
            ("fill", "fill", "fill_operands"),
            ("store", "store", "store_operands"),
            ("expect", "expect", "expect_operands"),
            ("exchange", "exchange", "exchange_operands"),
            ("copy", "copy", "copy_operands"),
            ("gemm", "gemm", "gemm_representation"),
            ("pack3", "pack3", "pack3_operands"),
            ("regroup3", "regroup3", "regroup3_operands"),
            ("diagonalScale", "diagonal_scale", "diagonal_scale_operands"),
            ("diagonalAdjoint", "diagonal_adjoint", "diagonal_adjoint_operands"),
            ("diagonalPair", "diagonal_pair", "diagonal_pair_operands"),
        ]
    },
}
STRUCTURAL_THEOREMS = {
    "VastitasKernel.Indexed.Core." + origin: "VastitasOracle.MidIR." + theorem + "_constructor_coverage"
    for origin, theorem in [
        ("Term.variable", "variable"), ("Term.scope", "scope"), ("Term.letE", "let"),
        ("Term.branch", "branch"), ("Term.region", "region"), ("Flow.jump", "jump"), ("Flow.branch", "flow_branch"),
        ("Flow.letE", "flow_let"), ("Flow.join", "join"), ("Flow.loop", "loop")]
}


# Schema 3 rows. Only an admitted row has an opcode, its fixtures and its lowering
# theorem; a registry row cites the closure theorem of its MidIR declaration; a
# carried row names the row whose payload carries it and the compiled theorem that
# its carrier lowers it; a held row names the MidIR place that
# holds its declaration's values verbatim and that place's theorem; an
# unreachable row lies outside the closure of the checked input and of MidIR and
# cites nothing; an erased row lies inside the closure of the checked input,
# outside that of MidIR, names nothing the lowering reads and cites nothing; an
# excluded row keeps its compiled opcode and theorem and adds the theorem that no
# checked public input reaches it; a pending row keeps its planned opcode.
ROW_KEYS = {"origin", "disposition", "owner", "opcode", "evidence", "carrier", "fixtures", "reason"}
DISPOSITIONS = ("pending", "admitted", "registry", "carried", "held", "unreachable", "erased", "excluded")
# The types whose closure, which the compiled export computes, holds every value
# of a checked public request and of a MidIR module of either phase. Changing them
# is a reviewable scope change.
REACHABILITY_ROOTS = ["VastitasKernel.ResourceSource.Wire.CheckedInput", "VastitasKernel.MidIR.Module"]
# The namespaces of the lowering whose definitions an erased declaration must not
# appear in, and the observations among them that lower nothing.
LOWERING_NAMESPACES = ["VastitasKernel.MidIR", "VastitasKernel.LLVM", "VastitasKernel.Storage.Native"]
LOWERING_OBSERVATIONS = ["VastitasKernel.LLVM.Census"]
FIXTURE = re.compile(r"llvm/fixtures/[A-Z][A-Za-z0-9]*\.vast\Z")
# A checked theorem of the oracle or kernel, as the compiled export names it.
LEAN_NAME = re.compile(r"Vastitas(?:Oracle|Kernel)(?:\.[A-Za-z_][A-Za-z_0-9']*)+\Z")
TYPE_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\s*\.\s*[A-Za-z_][A-Za-z_0-9']*)*")


class CoverageError(ValueError):
    """The inventory or evidence is incomplete or has drifted."""


# The closed registry of #751. Its vocabulary is fixed here; the compiled Lean
# registry and the reviewed copy must agree entry by entry.
REGISTRY_FAMILIES = {"pure", "control", "memory", "tensor", "numerical", "reverse", "indexed"}
REGISTRY_EFFECTS = {"value", "ordered", "transfer"}
REGISTRY_SIGNATURES = {"fixed", "carrier", "lookup", "comparison", "target", "declared", "instance", "nominal", "edges", "words", "receipt", "extents", "cell", "payload"}
REGISTRY_LOWERINGS = {"same", "resolve", "plan", "image"}
REGISTRY_PHASES = ("optimization", "execution")
REGISTRY_TAG = re.compile(r"[a-z][a-z0-9_]*(?:\.[a-z][a-z0-9_]*)*\.v[1-9][0-9]*\Z")
THEOREM = re.compile(r"Vastitas[A-Za-z]*(?:\.[A-Za-z_][A-Za-z_0-9']*)+\Z")
SYMBOL = re.compile(r"[a-z][a-z0-9_]*\Z")
# cli.Tests.Runtime regenerates this interface from the actual signatures.
RUNTIME_SOURCES = {"runtime_symbols": ("lean-kernel/native/runtime_abi.h",),
                   "storage_symbols": ("lean-kernel/native/runtime_abi.h",)}


def digest(value):
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


def lexical_views(source, language="lean", capture_literals=False):
    """Return comment-free text and a same-length view with literals masked.

    Nested block comments are recognized. Lean interpolated strings are handled
    recursively, so a quoted word in an interpolation cannot manufacture a
    top-level declaration. Unsupported Rust raw strings fail closed.
    """
    clean, masked, literals = list(source), list(source), []

    def erase(start, end, comments=False):
        for index in range(start, end):
            if source[index] != "\n":
                masked[index] = " "
                if comments:
                    clean[index] = " "

    def string_end(start):
        interpolated = language == "lean" and start > 0 and source[start - 1] == "!"
        cursor = start + 1
        while cursor < len(source):
            char = source[cursor]
            if char == "\\":
                cursor += 2
            elif char == '"':
                return cursor + 1
            elif interpolated and char == "{":
                if source.startswith("{{", cursor):
                    cursor += 2
                    continue
                depth = 1
                cursor += 1
                while cursor < len(source) and depth:
                    if source[cursor] == '"':
                        cursor = string_end(cursor)
                    elif source[cursor] == "{":
                        depth += 1
                        cursor += 1
                    elif source[cursor] == "}":
                        depth -= 1
                        cursor += 1
                    else:
                        cursor += 1
                if depth:
                    raise CoverageError("unterminated interpolated string")
            else:
                cursor += 1
        raise CoverageError("unterminated string")

    position = 0
    line_comment = "--" if language == "lean" else "//"
    block_open, block_close = (("/-", "-/") if language == "lean" else ("/*", "*/"))
    while position < len(source):
        if source.startswith(line_comment, position):
            end = source.find("\n", position)
            end = len(source) if end < 0 else end
            erase(position, end, True)
            position = end
        elif source.startswith(block_open, position):
            start, depth = position, 1
            position += 2
            while position < len(source) and depth:
                if source.startswith(block_open, position):
                    depth += 1
                    position += 2
                elif source.startswith(block_close, position):
                    depth -= 1
                    position += 2
                else:
                    position += 1
            if depth:
                raise CoverageError("unterminated block comment")
            erase(start, position, True)
        elif source[position] == '"':
            if language == "rust" and re.search(r"r#*$", source[:position]):
                raise CoverageError("unsupported Rust raw string")
            end = string_end(position)
            literals.append((position, end))
            erase(position, end)
            position = end
        elif source[position] == "'" and (position == 0 or not (
                source[position - 1].isalnum() or source[position - 1] in "_'")):
            # Rust lifetimes (e.g. &'static) are names, not character literals.
            match = re.match(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'", source[position:])
            if match:
                end = position + len(match.group())
                literals.append((position, end))
                erase(position, end)
                position = end
            else:
                position += 1
        else:
            position += 1
    result = ("".join(clean), "".join(masked))
    return (*result, literals) if capture_literals else result


def normalize(source):
    """Normalize token spacing, preserving every literal byte."""
    clean, _, literals = lexical_views(source, capture_literals=True)
    literal_ends = dict(literals)
    tokens, position = [], 0
    while position < len(clean):
        if clean[position].isspace():
            position += 1
        elif position in literal_ends:
            end = literal_ends[position]
            tokens.append(clean[position:end])
            position = end
        else:
            match = re.match(r"[\w']+|[^\w\s]", clean[position:])
            if match is None:
                raise CoverageError("unsupported schema token")
            tokens.append(match.group())
            position += len(match.group())
    return " ".join(tokens)


def qualified(scopes, name):
    if name.startswith("_root_."):
        return name[7:]
    return ".".join([value for kind, value in scopes if kind == "namespace"] + [name])


def scan_declarations(source, path):
    """Inventory every explicit inductive/record in one reviewed source file."""
    clean, masked = lexical_views(source)
    lines, visible = clean.splitlines(keepends=True), masked.splitlines(keepends=True)
    scopes, declarations = [], []
    index = 0
    while index < len(lines):
        line = visible[index].rstrip()
        scope = SCOPE.fullmatch(line)
        if scope:
            kind, name = scope.groups()
            if kind == "end":
                if not scopes:
                    raise CoverageError(f"{path}: unmatched end")
                _, opening = scopes.pop()
                if name is not None and name != opening:
                    raise CoverageError(f"{path}: mismatched scope end {name}")
            else:
                if kind == "namespace" and not name:
                    raise CoverageError(f"{path}: unnamed namespace")
                scopes.append((kind, name or ""))
            index += 1
            continue
        indentation = len(line) - len(line.lstrip())
        match = DECL.match(line.lstrip())
        if match is not None and indentation and not any(kind == "mutual" for kind, _ in scopes):
            raise CoverageError(f"{path}:{index + 1}: unsupported indented declaration")
        if match is None:
            # Modifiers/indentation/mutual declarations need scanner review.
            if re.search(r"\b(?:inductive|structure)\s", line) or line.startswith("|"):
                raise CoverageError(f"{path}:{index + 1}: unsupported declaration syntax")
            index += 1
            continue
        end = index + 1
        while end < len(lines) and (not visible[end].strip() or
                len(visible[end]) - len(visible[end].lstrip()) > indentation):
            end += 1
        block, block_visible = "".join(lines[index:end]), "".join(visible[index:end])
        where = re.search(r"\bwhere\b", block_visible)
        if where is None:
            raise CoverageError(f"{path}:{index + 1}: declaration without explicit where")
        name = qualified(scopes, match.group("name"))
        body, body_visible = block[where.end():], block_visible[where.end():]
        deriving = re.search(r"(?m)^\s*deriving\b", body_visible)
        if deriving:
            body, body_visible = body[:deriving.start()], body_visible[:deriving.start()]
        record = {"id": name, "source": path, "kind": match.group("kind"),
                  "header": normalize(block[:where.start()])}
        if match.group("kind") == "structure":
            record["fields"] = normalize(body)
        else:
            starts, depth = [], []
            pairs = {"(": ")", "[": "]", "{": "}"}
            for offset, char in enumerate(body_visible):
                if char in pairs:
                    depth.append(pairs[char])
                elif char in ")]}":
                    if not depth or depth.pop() != char:
                        raise CoverageError(f"{path}: unbalanced constructor signature in {name}")
                elif char == "|" and not depth:
                    starts.append(offset)
            if depth or not starts or body_visible[:starts[0]].strip():
                raise CoverageError(f"{path}: unsupported constructor list in {name}")
            constructors = []
            for start, stop in zip(starts, starts[1:] + [len(body)]):
                signature = body[start + 1:stop].strip()
                ctor = re.match(rf"({NAME})(?=\s|$)", signature)
                if ctor is None:
                    raise CoverageError(f"{path}: unsupported constructor in {name}")
                constructors.append({"id": f"{name}.{ctor.group(1)}", "signature": normalize(signature)})
            if len({item["id"] for item in constructors}) != len(constructors):
                raise CoverageError(f"{path}: duplicate constructor in {name}")
            record["constructors"] = constructors
        declarations.append(record)
        index = end
    if scopes:
        raise CoverageError(f"{path}: unclosed scope")
    return declarations


def parse_runtime_manifest(source):
    """Read the reviewed coverage roots independently of the host language."""
    try:
        manifest = tomllib.loads(source)
    except tomllib.TOMLDecodeError as error:
        raise CoverageError(f"invalid runtime manifest: {error}") from error
    if set(manifest) != {"package", "toolchain_libraries"}:
        raise CoverageError("unexpected runtime manifest fields")

    def names(values):
        if not isinstance(values, list) or any(not isinstance(item, str) or not item for item in values):
            raise CoverageError("runtime manifest needs literal string lists")
        if len(set(values)) != len(values):
            raise CoverageError("duplicate runtime manifest item")
        return values

    packages = manifest["package"]
    if not isinstance(packages, list) or not packages:
        raise CoverageError("missing runtime package")
    ids = set()
    for package in packages:
        if not isinstance(package, dict) or set(package) - {"base"} != {"id", "name", "directory", "files", "forbidden", "modules"}:
            raise CoverageError("incomplete runtime package")
        if package.get("base", "kernel") not in ("kernel", "repository"):
            raise CoverageError("unknown runtime source base")
        if any(not isinstance(package[key], str) for key in ("id", "name", "directory")):
            raise CoverageError("runtime package field type mismatch")
        if not re.fullmatch(r"[A-Z][A-Z0-9_]*", package["id"]) or package["id"] in ids:
            raise CoverageError("invalid or duplicate runtime package declaration")
        ids.add(package["id"])
        for field in ("files", "forbidden", "modules"):
            names(package[field])
    return packages, names(manifest["toolchain_libraries"])


def relative_path(value):
    if not isinstance(value, str) or "\\" in value or value.startswith("/") or ".." in value.split("/"):
        raise CoverageError(f"non-repository-relative path: {value!r}")
    return value


def runtime_inventory(root):
    manifest = root / "config/midir-runtime.toml"
    packages, libraries = parse_runtime_manifest(manifest.read_text())
    owners = {}
    for package in packages:
        relative_path(package["directory"])
        if not package["modules"] and not package["files"]:
            raise CoverageError("empty runtime package")
        for module in package["modules"]:
            if not MODULE.fullmatch(module):
                raise CoverageError(f"unsupported runtime module {module}")
            library = module.split(".")[0]
            if library in owners and owners[library]["id"] != package["id"]:
                raise CoverageError(f"ambiguous runtime module owner: {library}")
            if library in libraries:
                raise CoverageError(f"runtime shadows toolchain library: {library}")
            owners[library] = package
    def location(package):
        base = root if package.get("base") == "repository" else root / "lean-kernel"
        return base / package["directory"]

    modules, files = {}, []
    for package in packages:
        directory = location(package)
        for name in package["forbidden"]:
            if (directory / relative_path(name)).exists():
                raise CoverageError(f"forbidden runtime file: {package['id']}/{name}")
        for name in package["files"]:
            path = directory / relative_path(name)
            if not path.is_file():
                raise CoverageError(f"missing runtime input: {package['id']}/{name}")
            files.append({"source": path.relative_to(root).as_posix(),
                          "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    pending = [module for package in packages for module in package["modules"]]
    while pending:
        module = pending.pop()
        if module in modules:
            continue
        owner = owners.get(module.split(".")[0])
        if owner is None:
            if module.split(".")[0] not in libraries:
                raise CoverageError(f"unregistered external runtime import: {module}")
            continue
        if not MODULE.fullmatch(module):
            raise CoverageError(f"unsupported runtime module {module}")
        path = location(owner) / (module.replace(".", "/") + ".lean")
        if not path.is_file():
            raise CoverageError(f"missing runtime module: {module}")
        source = path.read_text()
        imports = sorted(set(lean_imports(source)))
        modules[module] = {"module": module, "package": owner["id"],
                           "source": path.relative_to(root).as_posix(), "imports": imports,
                           "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        pending.extend(imports)
    return {"manifest": "config/midir-runtime.toml", "manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest(),
            "packages": packages,
            "toolchain_libraries": libraries, "modules": [modules[key] for key in sorted(modules)],
            "files": sorted(files, key=lambda item: item["source"])}


def inventory(root):
    declarations = []
    for source in SOURCES:
        declarations.extend(scan_declarations((root / source).read_text(), source))
    if len({item["id"] for item in declarations}) != len(declarations):
        raise CoverageError("duplicate declaration identity")
    return {"sources": list(SOURCES), "declarations": sorted(declarations, key=lambda item: item["id"]),
            "runtime": runtime_inventory(root)}


def pending_ledger(root, base_commit):
    schema = inventory(root)
    coverage = []
    for declaration in schema["declarations"]:
        for constructor in declaration.get("constructors", []):
            origin = constructor["id"]
            coverage.append({"origin": origin, "disposition": "pending", "owner": "#751",
                             "opcode": "midir." + origin.removeprefix("VastitasKernel."),
                             "evidence": [], "carrier": None, "fixtures": [],
                             "reason": "Requires typed MidIR lowering, closed registry entry and preservation evidence."})
    return {"schema_version": 3, "scope": "constructor coverage only; no compiler admission",
            "snapshot": {"base_commit": base_commit, "schema_sha256": digest(schema)},
            "schema": schema, "coverage": sorted(coverage, key=lambda item: item["origin"])}


def validate(ledger, actual, require_complete=False):
    if (set(ledger) != {"schema_version", "scope", "snapshot", "schema", "coverage"} or
            type(ledger["schema_version"]) is not int or ledger["schema_version"] != 3):
        raise CoverageError("unsupported coverage ledger schema")
    if ledger["scope"] != "constructor coverage only; no compiler admission":
        raise CoverageError("coverage ledger must not claim compiler admission")
    snapshot = ledger["snapshot"]
    if set(snapshot) != {"base_commit", "schema_sha256"} or not re.fullmatch(r"[0-9a-f]{40}", snapshot["base_commit"]):
        raise CoverageError("snapshot requires a full base commit and a separate schema digest")
    if not HASH.fullmatch(snapshot["schema_sha256"]) or snapshot["schema_sha256"] != digest(ledger["schema"]):
        raise CoverageError("ledger schema digest mismatch")
    if ledger["schema"] != actual:
        expected = {item["id"]: item for item in ledger["schema"]["declarations"]}
        current = {item["id"]: item for item in actual["declarations"]}
        changed = sorted(key for key in expected.keys() | current.keys() if expected.get(key) != current.get(key))
        details = ", ".join(changed[:8]) or "runtime inputs or source inventory"
        raise CoverageError(f"source schema drift: {details}; regenerate a pending candidate and review the diff")
    constructors = {ctor["id"]: (decl, ctor) for decl in actual["declarations"] for ctor in decl.get("constructors", [])}
    rows, counts = {}, {status: 0 for status in DISPOSITIONS}
    for item in ledger["coverage"]:
        if not isinstance(item, dict) or set(item) != ROW_KEYS:
            raise CoverageError("incomplete constructor disposition")
        origin = item["origin"]
        if origin not in constructors or origin in rows:
            raise CoverageError(f"unknown or duplicate constructor disposition: {origin}")
        status = item["disposition"]
        if status not in counts:
            raise CoverageError(f"unknown disposition for {origin}")
        if not isinstance(item["owner"], str) or not re.fullmatch(r"#[1-9][0-9]*", item["owner"]):
            raise CoverageError(f"missing issue owner for {origin}")
        opcode, evidence, carrier, fixtures = item["opcode"], item["evidence"], item["carrier"], item["fixtures"]
        if (not isinstance(item["reason"], str) or not item["reason"].strip() or not isinstance(evidence, list)
                or not isinstance(fixtures, list) or not all(isinstance(name, str) for name in evidence + fixtures)
                or len(set(evidence)) != len(evidence) or len(set(fixtures)) != len(fixtures)):
            raise CoverageError(f"missing disposition reason/evidence for {origin}")
        if status == "pending":
            if not isinstance(opcode, str) or not MODULE.fullmatch(opcode) or not opcode.startswith("midir."):
                raise CoverageError(f"missing exact planned opcode for {origin}")
            if evidence or carrier is not None or fixtures:
                raise CoverageError(f"unrecognized evidence schema for {origin}: a pending row has no evidence, carrier or fixture")
        elif status == "admitted":
            admitted_mapping(origin, opcode, evidence)
            if carrier is not None or not fixtures:
                raise CoverageError(f"an admitted row names its fixtures and no carrier: {origin}")
        elif status == "held":
            if (opcode is not None or fixtures or not isinstance(carrier, str) or not LEAN_NAME.fullmatch(carrier)
                    or len(evidence) != 1 or not LEAN_NAME.fullmatch(evidence[0])):
                raise CoverageError(f"a held row names its MidIR holder and that holder's theorem: {origin}")
        elif status == "excluded":
            if carrier is not None or fixtures or len(evidence) < 2 or not LEAN_NAME.fullmatch(evidence[-1]):
                raise CoverageError(f"an excluded row names its compiled lowering, the theorem that excludes it and no fixture: {origin}")
            admitted_mapping(origin, opcode, evidence[:-1])
        elif status in ("unreachable", "erased"):
            if opcode is not None or fixtures or carrier is not None or evidence:
                raise CoverageError(f"an {status} row names no opcode, fixture, carrier or evidence: {origin}")
        else:
            if opcode is not None or fixtures:
                raise CoverageError(f"only an admitted row has an opcode or fixtures: {origin}")
            if status == "carried":
                if not isinstance(carrier, str) or len(evidence) != 1 or not LEAN_NAME.fullmatch(evidence[0]):
                    raise CoverageError(f"a carried row names its carrier and the theorem that its carrier lowers it: {origin}")
            elif carrier is not None or not evidence:
                raise CoverageError(f"unrecognized evidence schema for {origin}")
            elif status == "registry" and (len(evidence) != 1 or not origin.startswith("VastitasKernel.MidIR.")):
                raise CoverageError(f"a registry row is a MidIR constructor with one closure theorem: {origin}")
        rows[origin] = item
        counts[status] += 1
    if set(rows) != set(constructors):
        raise CoverageError("missing constructor dispositions: " + ", ".join(sorted(set(constructors) - set(rows))[:8]))
    declared = {decl["id"] for decl in actual["declarations"]}
    for origin, item in rows.items():
        chain = [origin]
        while item["disposition"] == "carried":
            carrier = item["carrier"]
            if carrier not in rows or carrier in chain:
                raise CoverageError(f"the carrier of {chain[-1]} is not another ledger origin or forms a cycle")
            declaration, _ = constructors[chain[-1]]
            holder, constructor = constructors[carrier]
            if declaration["id"] not in payload_types(constructor["signature"], holder["id"], declared):
                raise CoverageError(f"the payload of {carrier} does not carry {declaration['id']}")
            # A constructor of the same declaration is a recursive payload: it
            # recurses into the value and covers no other constructor.
            if holder["id"] == declaration["id"]:
                raise CoverageError(f"{carrier} is a recursive payload of {declaration['id']} and carries none of its constructors")
            chain.append(carrier)
            item = rows[carrier]
        if item["disposition"] not in {"admitted", "registry"} and len(chain) > 1:
            raise CoverageError(f"the carrier chain of {origin} ends in a {item['disposition']} row")
    if require_complete and (counts["pending"] or not counts["admitted"]):
        raise CoverageError("MidIR coverage is incomplete; the constructor guard is not release acceptance")
    return counts


def payload_types(signature, holder, declared):
    """The inventoried declarations that a constructor signature names.

    Each name resolves as Lean resolves it in the namespace of the holder
    declaration: the innermost enclosing namespace that declares it wins, so a
    short name never stands for a declaration of the same name elsewhere. A
    name that resolves to no inventoried declaration carries nothing."""
    namespace = holder.split(".")[:-1]
    found = set()
    for token in TYPE_NAME.findall(signature):
        name = re.sub(r"\s+", "", token)
        for depth in range(len(namespace), -1, -1):
            candidate = ".".join(namespace[:depth] + [name])
            if candidate in declared:
                found.add(candidate)
                break
    return found


def admitted_mapping(origin, opcode, evidence):
    """An admitted row has the checked opcode and constructor theorem, or a structural binding theorem."""
    if opcode is None or origin in STRUCTURAL_THEOREMS:
        if opcode is not None or origin not in STRUCTURAL_THEOREMS or evidence != [STRUCTURAL_THEOREMS[origin]]:
            raise CoverageError(f"structural lowering requires its checked binding theorem and no opcode: {origin}")
        return
    if isinstance(opcode, str) and opcode in STORAGE_PATHS:
        if evidence != [STORAGE_PATHS[opcode]]:
            raise CoverageError(f"a storage constructor cites the theorem of its storage path: {origin}")
        return
    if isinstance(opcode, list):
        if origin not in EXACT_MAPPINGS or opcode != EXACT_MAPPINGS[origin][1]:
            raise CoverageError(f"unknown opcode alternatives for {origin}")
    elif not isinstance(opcode, str) or not MODULE.fullmatch(opcode) or not opcode.startswith("midir."):
        raise CoverageError(f"missing exact planned opcode for {origin}")
    if origin in EXACT_MAPPINGS:
        label, expected_opcode, theorem = EXACT_MAPPINGS[origin]
        if (opcode, evidence) != (expected_opcode, [theorem]):
            raise CoverageError(f"{label} requires its checked opcode and constructor theorem: {origin}")
    elif evidence not in ([LITERAL_THEOREM], [FINITE_TAG_THEOREM], [LOOKUP_THEOREM]):
        raise CoverageError(f"missing checked local lowering theorem for {origin}")


def validate_references(ledger, root=ROOT):
    """Admitted fixtures exist, and tests/midir_coverage.lean lowers them."""
    cases = tomllib.loads((root / CORPUS).read_text()).get("case", [])
    packages = {case["id"] for case in cases if case["kind"] == "package" and case["expect"] == "accept"}
    for item in ledger["coverage"]:
        for fixture in item["fixtures"]:
            if not (FIXTURE.fullmatch(fixture) and (root / fixture).is_file()) and fixture not in packages:
                raise CoverageError(f"unknown fixture {fixture} for {item['origin']}: use llvm/fixtures/<Name>.vast "
                                    "or an accepting package case of the corpus")


def validate_registry(registry, ledger, root=ROOT):
    """Check the reviewed registry, its use by the ledger and its runtime symbols without Lean."""
    if (set(registry) != {"schema_version", "scope", "entries", "closure", "runtime_symbols", "storage_symbols"}
            or type(registry["schema_version"]) is not int or registry["schema_version"] != 2):
        raise CoverageError("unsupported MidIR registry schema")
    if registry["scope"] != "closed MidIR registry; no compiler admission":
        raise CoverageError("MidIR registry must not claim compiler admission")
    entries, tags = registry["entries"], set()
    if not isinstance(entries, list) or not entries:
        raise CoverageError("empty MidIR registry")
    for entry in entries:
        if not isinstance(entry, dict) or set(entry) != {"tag", "family", "phases", "effect", "signature", "lowering", "evidence"}:
            raise CoverageError("incomplete MidIR registry entry")
        tag = entry["tag"]
        if not isinstance(tag, str) or not REGISTRY_TAG.fullmatch(tag) or tag in tags:
            raise CoverageError(f"invalid or duplicate registry tag: {tag}")
        tags.add(tag)
        phases = entry["phases"]
        if (entry["family"] not in REGISTRY_FAMILIES or entry["effect"] not in REGISTRY_EFFECTS
                or not isinstance(phases, list) or not phases or phases != [p for p in REGISTRY_PHASES if p in phases]):
            raise CoverageError(f"invalid family, effect or phases for {tag}")
        signature, lowering = entry["signature"], entry["lowering"]
        if not isinstance(signature, dict) or signature.get("rule") not in REGISTRY_SIGNATURES:
            raise CoverageError(f"unknown typing rule for {tag}")
        if set(signature) != ({"rule", "operands", "result"} if signature["rule"] == "fixed" else {"rule"}):
            raise CoverageError(f"malformed typing rule for {tag}")
        if not isinstance(lowering, dict) or lowering.get("rule") not in REGISTRY_LOWERINGS:
            raise CoverageError(f"unknown lowering for {tag}")
        if set(lowering) != ({"rule", "target"} if lowering["rule"] == "resolve" else {"rule"}):
            raise CoverageError(f"malformed lowering for {tag}")
        evidence = entry["evidence"]
        if (not isinstance(evidence, list) or not evidence or len(set(evidence)) != len(evidence)
                or not all(isinstance(name, str) and THEOREM.fullmatch(name) for name in evidence)):
            raise CoverageError(f"registry entry without checked evidence: {tag}")
    by_tag = {entry["tag"]: entry for entry in entries}
    for entry in entries:
        rule, phases = entry["lowering"]["rule"], entry["phases"]
        if rule == "resolve":
            target = by_tag.get(entry["lowering"]["target"])
            if (phases != ["optimization"] or target is None or target["phases"] != ["execution"]
                    or target["lowering"]["rule"] != "image"):
                raise CoverageError(f"resolved entry needs an execution-only image: {entry['tag']}")
        elif rule == "plan" and phases != ["optimization"]:
            raise CoverageError(f"a planned storage entry is optimization-only: {entry['tag']}")
        elif rule == "image" and phases != ["execution"]:
            raise CoverageError(f"an image entry is execution-only: {entry['tag']}")
        elif rule == "same" and phases != list(REGISTRY_PHASES):
            raise CoverageError(f"an unchanged entry occurs in both phases: {entry['tag']}")
    closure = registry["closure"]
    if (not isinstance(closure, list) or not all(isinstance(item, dict) and set(item) == {"declaration", "theorem"}
                                                 and isinstance(item["declaration"], str) and isinstance(item["theorem"], str)
                                                 and item["declaration"].startswith("VastitasKernel.MidIR.")
                                                 and THEOREM.fullmatch(item["theorem"]) for item in closure)
            or len({item["declaration"] for item in closure}) != len(closure)):
        raise CoverageError("invalid registry closure")
    closing = {item["declaration"]: item["theorem"] for item in closure}
    declarations = {ctor["id"]: decl["id"] for decl in ledger["schema"]["declarations"] for ctor in decl.get("constructors", [])}
    for item in ledger["coverage"]:
        if item["disposition"] == "admitted" and item["opcode"] is not None:
            opcodes = item["opcode"] if isinstance(item["opcode"], list) else [item["opcode"]]
            unknown = [op for op in opcodes if not isinstance(op, str) or op.removeprefix("midir.") not in tags]
            if unknown:
                raise CoverageError(f"ledger opcode is not registered: {item['origin']}: {unknown}")
            for op in opcodes:
                if op in STORAGE_PATHS and STORAGE_PATHS[op] not in by_tag[op.removeprefix("midir.")]["evidence"]:
                    raise CoverageError(f"the registry does not list the theorem of the storage path: {item['origin']}")
        if item["disposition"] == "registry":
            theorem = closing.get(declarations.get(item["origin"]))
            if theorem is None or item["evidence"] != [theorem]:
                raise CoverageError(f"a registry row cites the closure theorem of its declaration: {item['origin']}")
    for field, sources in RUNTIME_SOURCES.items():
        symbols = registry[field]
        if (not isinstance(symbols, list) or not symbols or len(set(symbols)) != len(symbols)
                or not all(isinstance(name, str) and SYMBOL.fullmatch(name) for name in symbols)):
            raise CoverageError(f"invalid {field}")
        text = "".join((root / source).read_text() for source in sources)
        prefix = "vastitas_" if field == "runtime_symbols" else "vq_storage_"
        missing = [name for name in symbols if not name.startswith(prefix) or not re.search(rf"\b{name}\s*\(", text)]
        if missing:
            raise CoverageError(f"runtime does not define {field}: {', '.join(missing)}")
    return len(entries)


def check_registry(registry, report):
    """The compiled Lean registry, its evidence and its symbols must equal the reviewed copy."""
    if not isinstance(report, dict) or set(report) != {"carried", "closure", "excluded", "held", "lowerings", "reachable",
                                                    "registry", "runtime_symbols", "storage", "storage_symbols"}:
        raise CoverageError("invalid compiled registry report")
    for field in ("closure", "runtime_symbols", "storage_symbols"):
        if report[field] != registry[field]:
            raise CoverageError(f"compiled {field} differ from the reviewed registry")
    compiled = report["registry"]
    if not isinstance(compiled, list) or [e.get("tag") if isinstance(e, dict) else None for e in compiled] != [
            e["tag"] for e in registry["entries"]]:
        raise CoverageError("compiled registry tags differ from the reviewed registry")
    changed = [e["tag"] for e, c in zip(registry["entries"], compiled) if e != c]
    if changed:
        raise CoverageError("compiled registry entries differ: " + ", ".join(changed))


def check_lowerings(ledger, rows, storage=None):
    """Resolve every local mapping against the proved registry in the built Oracle.

    `storage` lists the compiled storage paths: the declarations and the further
    constructors of each, its opcode and its theorem. An admitted constructor
    without its own compiled row takes the opcode and the theorem of the path
    that names it, or else of the path of its declaration."""
    expected = {}
    for row in rows:
        if (set(row) != {"origin", "opcode", "theorem"} or not isinstance(row["origin"], str)
                or not isinstance(row["theorem"], str)):
            raise CoverageError("invalid compiled lowering row")
        origin = row["origin"]
        if origin in expected:
            raise CoverageError(f"duplicate compiled lowering for {origin}")
        opcode = row["opcode"]
        if isinstance(opcode, list):
            if (len(opcode) < 2 or not all(isinstance(op, str) and MODULE.fullmatch(op) for op in opcode)
                    or len(set(opcode)) != len(opcode)):
                raise CoverageError(f"invalid compiled opcode alternatives for {origin}")
            opcode = ["midir." + op for op in opcode]
        elif isinstance(opcode, str) and MODULE.fullmatch(opcode):
            opcode = "midir." + opcode
        elif opcode is not None:
            raise CoverageError("invalid compiled lowering row")
        expected[origin] = (opcode, [row["theorem"]])
    if storage is not None:
        named, declared = {}, {}
        for path in storage if isinstance(storage, list) and storage else [None]:
            if (not isinstance(path, dict) or set(path) != {"declarations", "constructors", "opcode", "theorem"}
                    or not all(isinstance(path[key], list) and all(isinstance(name, str) for name in path[key])
                               for key in ("declarations", "constructors"))
                    or not isinstance(path["opcode"], str) or not MODULE.fullmatch(path["opcode"])
                    or not isinstance(path["theorem"], str)
                    or not named.keys().isdisjoint(path["constructors"])
                    or not declared.keys().isdisjoint(path["declarations"])):
                raise CoverageError("invalid compiled storage path")
            mapping = ("midir." + path["opcode"], [path["theorem"]])
            named |= dict.fromkeys(path["constructors"], mapping)
            declared |= dict.fromkeys(path["declarations"], mapping)
        owner = {ctor["id"]: decl["id"] for decl in ledger["schema"]["declarations"] for ctor in decl.get("constructors", [])}
        for r in ledger["coverage"]:
            mapping = named.get(r["origin"]) or declared.get(owner.get(r["origin"]))
            if r["disposition"] == "admitted" and r["origin"] not in expected and mapping is not None:
                expected[r["origin"]] = mapping
    # Every admitted or excluded mapping is the compiled one. A compiled mapping
    # that no row admits or excludes yet stays pending; it is never carried or
    # registered.
    recorded = {r["origin"]: (r["opcode"], r["evidence"]) for r in ledger["coverage"] if r["disposition"] == "admitted"}
    recorded |= {r["origin"]: (r["opcode"], r["evidence"][:-1]) for r in ledger["coverage"]
                 if r["disposition"] == "excluded"}
    pending = {r["origin"] for r in ledger["coverage"] if r["disposition"] == "pending"}
    changed = sorted(k for k in expected.keys() | recorded.keys()
                     if expected.get(k) != recorded.get(k) and not (k not in recorded and k in pending))
    if changed:
        raise CoverageError("compiled lowering differs from ledger: " + ", ".join(changed))


def check_carriers(ledger, rows):
    """Every carried row is a compiled one: its carrier and the theorem that the
    carrier's lowering accepts it. A compiled row that the ledger does not carry
    stays pending."""
    expected = {}
    for row in rows:
        if (not isinstance(row, dict) or set(row) != {"origin", "carrier", "theorem"}
                or not all(isinstance(row[key], str) for key in row) or row["origin"] in expected):
            raise CoverageError("invalid compiled carried row")
        expected[row["origin"]] = (row["carrier"], [row["theorem"]])
    recorded = {r["origin"]: (r["carrier"], r["evidence"]) for r in ledger["coverage"] if r["disposition"] == "carried"}
    pending = {r["origin"] for r in ledger["coverage"] if r["disposition"] == "pending"}
    changed = sorted(k for k in expected.keys() | recorded.keys()
                     if expected.get(k) != recorded.get(k) and not (k not in recorded and k in pending))
    if changed:
        raise CoverageError("compiled carrier differs from ledger: " + ", ".join(changed))


def check_excluded(ledger, exclusions):
    """The excluded rows are exactly the compiled exclusions: each names its
    constructor and, last in its evidence, the theorem that no checked public
    input reaches it."""
    if (not isinstance(exclusions, list) or not all(
            isinstance(e, dict) and set(e) == {"origin", "theorem"} and isinstance(e["origin"], str)
            and isinstance(e["theorem"], str) and LEAN_NAME.fullmatch(e["theorem"]) for e in exclusions)):
        raise CoverageError("invalid compiled exclusions")
    compiled = {(e["origin"], e["theorem"]) for e in exclusions}
    if len(compiled) != len(exclusions):
        raise CoverageError("duplicate compiled exclusion")
    recorded = {(r["origin"], r["evidence"][-1]) for r in ledger["coverage"] if r["disposition"] == "excluded"}
    if recorded != compiled:
        changed = sorted(origin for origin, _ in recorded ^ compiled)
        raise CoverageError("excluded rows differ from the compiled exclusions: " + ", ".join(changed))


def check_held(ledger, holders, reachable):
    """Compare the held, unreachable and erased rows with the closures that the
    compiled export computes. A held row's declaration lies in the closure of the
    type that its holder keeps, and the row cites the holder's theorem; an
    unreachable row's declaration lies outside the closure of the checked input
    and of MidIR; an erased row's declaration lies inside the first, outside the
    closure of MidIR, and no definition of the lowering names it. A row that the
    closures would allow but the ledger does not claim stays as it is: a compiled
    lowering or a carrier always takes precedence."""
    lists = ("declarations", "midir", "read")
    if (not isinstance(reachable, dict)
            or set(reachable) != {"roots", "lowering", "observations", *lists}
            or reachable["roots"] != REACHABILITY_ROOTS or reachable["lowering"] != LOWERING_NAMESPACES
            or reachable["observations"] != LOWERING_OBSERVATIONS
            or not all(isinstance(reachable[key], list) and all(isinstance(name, str) for name in reachable[key])
                       for key in lists)):
        raise CoverageError("invalid compiled reachability closure")
    closure, midir, read = (set(reachable[key]) for key in lists)
    if not midir <= closure or not read <= closure:
        raise CoverageError("the MidIR closure and the lowering's reads lie in the reachable closure")
    places = {}
    for holder in holders:
        if (not isinstance(holder, dict) or set(holder) != {"holder", "type", "theorem", "declarations"}
                or not all(isinstance(holder[key], str) for key in ("holder", "type", "theorem"))
                or not isinstance(holder["declarations"], list)
                or not all(isinstance(name, str) for name in holder["declarations"]) or holder["holder"] in places):
            raise CoverageError("invalid compiled holder")
        # A holder is a place of MidIR, so what it holds lies in the MidIR closure.
        if not set(holder["declarations"]) <= midir:
            raise CoverageError(f"the closure of {holder['holder']} leaves the MidIR closure")
        places[holder["holder"]] = holder
    owner = {ctor["id"]: decl["id"] for decl in ledger["schema"]["declarations"] for ctor in decl.get("constructors", [])}
    for row in ledger["coverage"]:
        declaration = owner.get(row["origin"])
        if row["disposition"] == "held":
            place = places.get(row["carrier"])
            if place is None or declaration not in place["declarations"] or row["evidence"] != [place["theorem"]]:
                raise CoverageError(f"no compiled holder keeps {row['origin']}")
        elif row["disposition"] == "unreachable" and (declaration is None or declaration in closure):
            raise CoverageError(f"a checked input or a MidIR module can hold {row['origin']}")
        elif row["disposition"] == "erased" and (declaration not in closure or declaration in midir):
            raise CoverageError(f"{row['origin']} is not checked data outside MidIR")
        elif row["disposition"] == "erased" and declaration in read:
            raise CoverageError(f"the lowering reads {row['origin']}")


def unique_json(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise CoverageError(f"duplicate JSON key {key}")
        result[key] = value
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--ledger", type=Path, default=None)
    parser.add_argument("--registry", type=Path, default=None)
    parser.add_argument("--inventory", action="store_true", help="print a fresh pending candidate; never overwrite a reviewed ledger")
    parser.add_argument("--require-complete", action="store_true", help="fail while any planned lowering remains pending")
    parser.add_argument("--check-lowerings", action="store_true", help="compare every local mapping and the reviewed registry with the compiled Lean registry")
    args = parser.parse_args()
    try:
        root = args.root.resolve()
        if args.inventory:
            commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
            print(json.dumps(pending_ledger(root, commit), ensure_ascii=False, indent=2))
        else:
            path = args.ledger or root / LEDGER
            ledger = json.loads(path.read_text(), object_pairs_hook=unique_json)
            actual = inventory(root)
            counts = validate(ledger, actual, args.require_complete)
            registry = json.loads((args.registry or root / REGISTRY).read_text(), object_pairs_hook=unique_json)
            entries = validate_registry(registry, ledger, root)
            validate_references(ledger, root)
            if args.check_lowerings or args.require_complete:
                command = ["lake", "-d", "lean", "env", "lean", "-DwarningAsError=true",
                           "--run", "scripts/export_midir_lowerings.lean"]
                report = json.loads(subprocess.check_output(command, cwd=root, text=True), object_pairs_hook=unique_json)
                check_registry(registry, report)
                check_lowerings(ledger, report["lowerings"], report["storage"])
                check_carriers(ledger, report["carried"])
                check_held(ledger, report["held"], report["reachable"])
                check_excluded(ledger, report["excluded"])
            print(json.dumps({"status": "covered", "compiler_admission": False,
                              "schema_sha256": digest(actual), "dispositions": counts,
                              "registry_entries": entries,
                              "runtime_modules": len(actual["runtime"]["modules"])}))
    except (CoverageError, OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(f"MidIR coverage error: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
