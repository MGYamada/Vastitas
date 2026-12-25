#!/usr/bin/env python3
"""Verify a live public boxed program's execution-model/bytes certificate."""
import argparse
from bisect import bisect_right
from collections import defaultdict
import hashlib
from itertools import chain
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
# The public driver runs the same module, `VastitasOracle.Capture`, which also
# traces package manifests.
CAPTURE = HERE / "Capture.lean"
# Wall seconds of the Official replay, as `officialLimit` in
# cli/Verification/Worker.lean: leanchecker replays the whole export, and on
# Linux CI it took more than 120 seconds for the closure Monad (#1073).
OFFICIAL_TIMEOUT = 240
sys.path.insert(0, str(HERE.parent / "official_exit"))
import fast_check as fast
from fast_check import official, require
from source_decode import INLINE_PACKAGES, declaration_modules, json_object
import source_program
from source_program import (BIND_TEXT_CHARS, INLINE_TEXT_CHARS, LITERAL_LEAF_CHARS, TEXT_NODES_PER_MODULE,
                            UNPACK_CHARS, WINDOW, chars_literal, packed_chars, sized_nodes, string_literal)

ROOT = official.ROOT
MAX_PHYSICAL_INPUTS = 8192
GOAL = "VastitasProof.obligation"
THEOREM = "VastitasProof.checked"
ROOTS = [*fast.AXIOMS, "Eq.refl", "id", "VastitasOracle.BoxedCertificate.Valid.mk",
         "VastitasOracle.BoxedCertificate.printedLines", "VastitasProof.packageOwners", "VastitasProof.physicalInputs",
         "VastitasProof.sourceDecoded", GOAL]
KINDS = {"Unit": ".unit", "Int": ".int", "Nat": ".nat", "Bool": ".bool", "Finite": ".finite", "Status": ".status", "Pair<Int>": "(.pair .int)", "Pair<Nat>": "(.pair .nat)"}
OPS = {f"{k}_{op}": f"(.{k} .{op})" for k in ("int", "nat") for op in ("add", "sub", "mul", "div")}
OPS.update(nat_int_div=".natIntDiv", int_nat_div=".intNatDiv", int_neg=".neg", nat_to_int=".natToInt")
for element in ("nat", "int"):
    OPS[f"{element}_pair"] = f"(.pair .{element})"
    OPS[f"{element}_pair_first"] = f"(.project .{element} true)"
    OPS[f"{element}_pair_second"] = f"(.project .{element} false)"
# The public driver elaborates up to this many consecutive generated modules in
# one Lean process (`modulesPerWorker` in cli/Verification/Modules.lean).
MODULES_PER_WORKER = 4
# It traces up to this many package manifests and scanned source texts of up
# to this many bytes in all in one Lean process, the first of them with the
# capture, and a larger one alone (`tracesPerWorker` and `traceBytesPerWorker`
# in cli/Verification.lean).
TRACES_PER_WORKER = 1024
TRACE_BYTES_PER_WORKER = 1 << 20


def trace_groups(sizes):
    """Positions in `sizes` for each tracing process, as `traceGroups` in
    cli/Verification.lean. The first group, possibly empty, goes with the
    capture."""
    groups, current, used = [[]], 0, 0
    for index, size in enumerate(sizes):
        if size > TRACE_BYTES_PER_WORKER:
            groups.append([index])
            continue
        if used + size > TRACE_BYTES_PER_WORKER or len(groups[current]) == TRACES_PER_WORKER:
            groups.append([])
            current, used = len(groups) - 1, 0
        groups[current].append(index)
        used += size
    return groups


def source_traces(work, files, manifest_paths, scan, request=False):
    """Copy each package manifest, and with `scan` each source text with a
    scan trigger, into `work` and plan its trace. Returns the trace file of
    each manifest path and of each scanned path, the Capture.lean arguments of
    each tracing process (the first goes with the capture) and the phase names
    of the later, trace-only ones. The arguments name files relative to
    `work`, where the processes run. With `request` the capture traces the
    package walk of the program's request instead of the scanned texts."""
    manifests, scans, traced = {}, {}, []
    for index, (path, offset, text) in enumerate(files, 1):
        data = text.encode("utf-8")
        if path in manifest_paths:
            (work / f"manifest{index}.toml").write_bytes(data)
            manifests[path] = work / f"manifest{index}.jsonl"
            traced.append((index, len(data), [f"manifest{index}.toml", f"manifest{index}.jsonl"]))
        elif scan and not request and not source_program.quiet(text):
            (work / f"scan{index}.txt").write_bytes(data)
            scans[path] = work / f"scan{index}.jsonl"
            traced.append((index, len(data), ["scan", f"scan{index}.txt", str(offset), f"scan{index}.jsonl"]))
    groups = trace_groups(size for _, size, _ in traced)
    arguments = [[argument for position in group for argument in traced[position][2]] for group in groups]
    names = [f"sourcetrace{traced[group[0]][0]}" for group in groups[1:]]
    return manifests, scans, arguments, names


def batch_source(modules, merged):
    """One Lean module that elaborates `modules` in order, as the public driver's
    batches do. Its header holds their imports outside the batch once each, with
    a module of an earlier batch replaced by that batch (`merged`). Each module's
    text follows in its own section, so that its options, opens and local
    attributes end with it."""
    members = {name for name, _ in modules}
    imports, bodies = [], []
    for _, text in modules:
        rest = text
        while rest.startswith("import "):
            target, _, rest = rest.removeprefix("import ").partition("\n")
            target = target.strip()
            if target not in members:
                target = merged.get(target, target)
                if target not in imports:
                    imports.append(target)
        bodies.append("section\n" + rest + ("\n" if rest and not rest.endswith("\n") else "") + "end\n")
    return "".join(f"import {target}\n" for target in imports) + "".join(bodies)


class Batches:
    """Elaborates generated modules in batches of `size` consecutive modules with
    `elaborate(phase, name, text)`. A batch is named after its last module and
    its phase after that name. With size 1 each module keeps its own text and
    phase, as before the public driver batched them."""

    def __init__(self, size, elaborate):
        require(size >= 1, "expected a positive batch size")
        self.size, self.elaborate, self.pending, self.merged = size, elaborate, [], {}

    def push(self, name, text, phase=None):
        self.pending.append((name, text, phase or name.lower()))
        if len(self.pending) == self.size:
            self.flush()

    def flush(self):
        if not self.pending:
            return
        name = self.pending[-1][0]
        if self.size == 1:
            _, text, phase = self.pending[0]
        else:
            text, phase = batch_source([(n, t) for n, t, _ in self.pending], self.merged), name.lower()
        self.elaborate(phase, name, text)
        for module, _, _ in self.pending:
            self.merged[module] = name
        self.pending = []

    def finish(self, last):
        self.flush()
        require(self.merged.get(last) == last, "the generated modules must end with the exported module")


def add_memory_argument(parser):
    def positive_mib(value):
        amount = int(value)
        if amount <= 0:
            raise argparse.ArgumentTypeError("expected a positive MiB limit")
        return amount

    parser.add_argument("--memory", type=positive_mib, default=1536, metavar="MiB",
                        help="Lean memory limit per capture or elaboration process (default: 1536 MiB)")


def lean_command(prefix, memory):
    return [prefix / "bin/lean", "-M", str(memory)]


PROOF = """by
  refine ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, typed, evaluated, ?_⟩
  exact VastitasOracle.BoxedCertificate.printedLines code headerBytes lines rfl linesChecked"""
# The kernel compares the printed lines of consecutive boxed functions of at
# most this many bytes of LLVM text in one declaration and module (#1061); a
# longer function is compared alone.
LINE_CHUNK_BYTES = 16384
OPS_PER_PIECE = 96

FLOW_PROOF = """by
  refine ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, typed, evaluated, ?_⟩
  exact VastitasOracle.FlowCertificate.printedLines code headerBytes lines rfl linesChecked"""

FINITE_PROOF = """by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, typed, evaluated, printed⟩"""
# The kernel checks, runs and prints a finite module in time and memory that
# grow with its bytes. Larger modules are outside the certified fragment
# until the evaluation is cheaper (#1050).
FINITE_MODULE_BYTES = 8192
# The proof of an exit-status entry or a Bool dispatch: the kernel checks the
# status and the printed bytes of the module in one helper module.
ENTRY_PROOF = """by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, evaluated, printed⟩"""
# The kernel prints a Bool dispatch in time and memory that grow with its
# bytes, mostly its sibling methods. Larger modules are outside the certified
# fragment.
DISPATCH_MODULE_BYTES = 8192
# The proof of a boxed exact library without `main`: the kernel compares the
# printed body lines of the module in one helper module. A library has no
# integer result.
LIBRARY_PROOF = """by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl,
    VastitasOracle.LibraryCertificate.printedLines code headerBytes lines rfl linesChecked⟩"""
# The proof of a table lookup library without `main`, unary, binary or behind
# a forwarding call: the kernel prints the module in one helper module.
TABLE_PROOF = """by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, printed⟩"""
# The kernel prints a boxed exact library or a lookup table in time and
# memory that grow with its bytes: on a 16 GiB Apple-silicon Mac, the lines of
# a 15 KB library took 3.2 GB. Larger modules are outside the certified
# fragment (#1077).
LIBRARY_MODULE_BYTES = 16384
STORAGE_PROOF = """by
  exact ⟨rfl, physicalInputs, packageOwners, sourceDecoded, rfl, graphChecked, statusChecked,
    VastitasOracle.StorageCertificate.printedLines code headerBytes lines rfl linesChecked⟩"""
# The kernel prints a storage module in time and memory that grow with its
# bytes. Larger modules are outside the certified fragment until printing in
# the kernel is cheaper.
STORAGE_MODULE_BYTES = 10240
# The kernel compares the printed lines of consecutive storage steps of at
# most this many bytes of LLVM text in one declaration and module.
STORAGE_CHUNK_BYTES = 4096
STORAGE_CALLEES = {"allocate": ".allocate", "drop": ".drop", "fill": ".fill", "store": ".store",
                   "expect": ".expect", "copy": ".copy", "gemm": ".gemm", "pack3": ".pack3",
                   "regroup3": ".regroup3", "diagonal_scale": ".diagonalScale",
                   "diagonal_adjoint": ".diagonalAdjoint", "diagonal_pair": ".diagonalPair"}
FINITE_WIDTHS = {"bit": ".bit", "word": ".word"}
FINITE_BINARY = {"and": ".band", "or": ".bor", "add": ".add", "mul": ".mul"}
FINITE_PREDICATES = {"eq": ".eq", "ne": ".ne", "ult": ".ult"}


def natural(value):
    require(type(value) is int and value >= 0, "invalid SSA index")
    return str(value)


def integer(value):
    require(type(value) is str and re.fullmatch(r"0|-?[1-9][0-9]*", value, re.ASCII), "invalid integer literal")
    return value


def instruction(step):
    match step:
        case ["nat" | "int" as kind, value]:
            literal = integer(value)
            require(kind == "int" or not literal.startswith("-"), "negative natural literal")
            return f".primitive (.{kind} ({literal}))"
        case ["invoke", callee, refs]:
            return f".invoke {natural(callee)} [{', '.join(map(natural, refs))}]"
        case ["apply", op, refs]:
            return f".primitive (.apply {OPS[op]} [{', '.join(map(natural, refs))}])"
    raise ValueError("unsupported boxed instruction")


def flow_op(step):
    match step:
        case ["unit"]:
            return ".unit"
        case ["compare", ("Nat" | "Int") as sort, tag, a, b]:
            ops = {f"exact.{k}.v1": k for k in ("eq", "ne", "lt", "le", "gt", "ge")}
            return f".exact (.compare {KINDS[sort]} .{ops[tag]} {natural(a)} {natural(b)})"
        case ["bool", bool() as v]:
            return ".boolean " + ("true" if v else "false")
        case ["not", a]:
            return ".boolNot " + natural(a)
        case ["and" | "or" | "eq" | "ne" as op, a, b]:
            return f".bool{op.title()} {natural(a)} {natural(b)}"
        case ["finite", value]:
            return ".finite " + natural(value)
        case ["status", value]:
            return f".status ({integer(value)})"
        case ["finite_eq" | "finite_ne" as op, a, b]:
            return f".finite{op[7:].title()} {natural(a)} {natural(b)}"
        case ["lookup", table, refs]:
            return f".lookup {natural(table)} [{', '.join(map(natural, refs))}]"
        case _:
            return instruction(step).replace(".primitive ", ".exact ", 1)


def flow_edge(e):
    target, refs = e
    return f"⟨{natural(target)}, [{', '.join(map(natural, refs))}]⟩"


def flow_block(b):
    match b["exit"]:
        case ["ret", r]:
            end = ".ret " + natural(r)
        case ["jump", e]:
            end = ".jump " + flow_edge(e)
        case ["branch", r, yes, no]:
            end = f".branch {natural(r)} {flow_edge(yes)} {flow_edge(no)}"
        case _:
            raise ValueError("unsupported control-flow terminator")
    params = ", ".join(KINDS[k] for k in b["params"])
    ops = ", ".join(map(flow_op, b["ops"]))
    return f"⟨[{params}], [{ops}], {end}⟩"


def flow_signature(f):
    """The parameters and the result that the callers of a function read."""
    return f"⟨[{', '.join(KINDS[k] for k in f['blocks'][0]['params'])}], {KINDS[f['result']]}⟩"


def status_byte(value):
    """A captured exit status or phi value, below 256, as a `UInt8` literal."""
    require(type(value) is int and 0 <= value < 256, "invalid exit status")
    return str(value)


def dispatch_body(body):
    """The body of a selected or sibling Bool method of a dispatch module."""
    if body == "argument":
        return "DispatchBool.Body.argument"
    require(type(body) is bool, "invalid dispatch method body")
    return f"(DispatchBool.Body.constant {str(body).lower()})"


def library_step(step):
    """One step of a straight-line boxed exact library."""
    term = flow_op(step)
    require(term.startswith(".exact "), "unsupported library step")
    return term.removeprefix(".exact ")


def library_fields(model):
    """The fields of a captured boxed exact library after its header."""
    def kind(name):
        require(type(name) is str and name in KINDS, "unsupported value kind")
        return KINDS[name]
    require(type(model.get("params")) is list and type(model.get("steps")) is list, "expected a JSON array")
    params = ", ".join(kind(name) for name in model["params"])
    steps = ", ".join(library_step(step) for step in model["steps"])
    return f"[{params}], {kind(model['result'])}, [{steps}], {natural(model['slot'])}"


def output_tags(model):
    """The output tags of a captured table."""
    require(type(model.get("outputs")) is list, "expected a JSON array")
    outputs = model["outputs"]
    require(all(type(tag) is int and 0 <= tag < 4096 for tag in outputs), "invalid output tag")
    return outputs


def table_fields(model):
    """The fields of a captured unary table, from its header, with the
    kernel's proof that it has at most 4096 rows."""
    outputs = output_tags(model)
    require(len(outputs) <= 4096, "a table has at most 4096 rows")
    return f"header, [{', '.join(map(str, outputs))}], by decide"


def binary_fields(model):
    """The fields of a captured binary table, from its header, with the
    kernel's proofs that it is rectangular and has at most 4096 entries."""
    height, width = model.get("height"), model.get("width")
    for side in ("height", "width"):
        value = model.get(side)
        require(type(value) is int and 0 <= value <= 4096, f"invalid table {side}")
    outputs = output_tags(model)
    require(len(outputs) == height * width and len(outputs) <= 4096,
            "a binary table has height times width entries, at most 4096")
    require(type(model.get("swapped")) is bool, "invalid table orientation")
    swapped = "true" if model["swapped"] else "false"
    return f"header, {height}, {width}, [{', '.join(map(str, outputs))}], by decide, by decide, {swapped}"


def dispatch_fields(model):
    """The fields of a captured Bool dispatch module after its header, with
    the kernel's proof that it has at most 4096 sibling methods."""
    for key in ("public", "argument"):
        require(type(model.get(key)) is bool, f"invalid dispatch field {key}")
    require(type(model.get("siblings")) is list, "expected a JSON array")
    siblings = [dispatch_body(body) for body in model["siblings"]]
    require(len(siblings) <= 4096, "a dispatch has at most 4096 sibling methods")
    return (f"{str(model['public']).lower()}, {dispatch_body(model['selected'])}, [{', '.join(siblings)}], "
            f"by decide, {str(model['argument']).lower()}, {status_byte(model['yes'])}, {status_byte(model['no'])}")


def finite_name(name):
    # The finite LLVM reader admits these identifiers only.
    require(type(name) is str and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,63}", name, re.ASCII),
            "invalid finite LLVM identifier")
    return official.lean_string(name)


def finite_word(value):
    require(type(value) is int and 0 <= value < 2**32, "invalid finite LLVM literal")
    return str(value)


def finite_operand(operand):
    match operand:
        case ["reg", name]:
            return f"(.reg {finite_name(name)})"
        case ["lit", value]:
            return f"(.literal {finite_word(value)})"
    raise ValueError("unsupported finite LLVM operand")


def finite_instr(op):
    match op:
        case ["binary", dst, kind, width, a, b]:
            return (f".binary {finite_name(dst)} {FINITE_BINARY[kind]} {FINITE_WIDTHS[width]} "
                    f"{finite_operand(a)} {finite_operand(b)}")
        case ["compare", dst, kind, width, a, b]:
            return (f".compare {finite_name(dst)} {FINITE_PREDICATES[kind]} {FINITE_WIDTHS[width]} "
                    f"{finite_operand(a)} {finite_operand(b)}")
        case ["call", dst, width, callee, list(args)]:
            args = ", ".join(f"⟨{FINITE_WIDTHS[w]}, {finite_operand(v)}⟩" for w, v in args)
            return f".call {finite_name(dst)} {FINITE_WIDTHS[width]} {finite_name(callee)} [{args}]"
        case ["phi", dst, width, list(incoming)]:
            pairs = ", ".join(f"({finite_operand(v)}, {finite_name(label)})" for v, label in incoming)
            return f".phi {finite_name(dst)} {FINITE_WIDTHS[width]} [{pairs}]"
    raise ValueError("unsupported finite LLVM instruction")


def finite_exit(end):
    match end:
        case ["ret", width, value]:
            return f".ret ⟨{FINITE_WIDTHS[width]}, {finite_operand(value)}⟩"
        case ["jump", label]:
            return ".jump " + finite_name(label)
        case ["branch", condition, yes, no]:
            return f".branch {finite_operand(condition)} {finite_name(yes)} {finite_name(no)}"
        case ["switch", value, miss, list(cases)]:
            arms = ", ".join(f"({finite_word(key)}, {finite_name(label)})" for key, label in cases)
            return f".switch {finite_operand(value)} {finite_name(miss)} [{arms}]"
    raise ValueError("unsupported finite LLVM terminator")


def finite_function(f):
    require(type(f["internal"]) is bool, "invalid finite LLVM linkage")
    params = ", ".join(f"({FINITE_WIDTHS[w]}, {finite_name(n)})" for w, n in f["params"])
    blocks = ", ".join(f"⟨{finite_name(b['label'])}, [{', '.join(map(finite_instr, b['ops']))}], "
                       f"{finite_exit(b['exit'])}⟩" for b in f["blocks"])
    return (f"⟨{finite_name(f['name'])}, {str(f['internal']).lower()}, {FINITE_WIDTHS[f['result']]}, "
            f"[{params}], [{blocks}]⟩")


def storage_words(values):
    require(type(values) is list and all(type(v) is int and 0 <= v < 2**64 for v in values),
            "invalid storage word")
    return ", ".join(map(str, values))


def storage_op(op):
    """One step of a storage module: a call, a constant branch or a jump."""
    match op:
        case ["call", str(name), arguments, list(tables)]:
            require(name in STORAGE_CALLEES, "unknown storage callee")
            terms = []
            for table in tables:
                match table:
                    case [bool(uniform), entries]:
                        terms.append(f"⟨{str(uniform).lower()}, [{storage_words(entries)}]⟩")
                    case _:
                        raise ValueError("invalid storage coefficient table")
            return f".call ⟨{STORAGE_CALLEES[name]}, [{storage_words(arguments)}], [{', '.join(terms)}]⟩"
        case ["branch", bool(condition), target]:
            return f".branch {str(condition).lower()} {natural(target)}"
        case ["jump", target]:
            return f".jump {natural(target)}"
    raise ValueError("unsupported storage step")


def resolve_module(base, logical, names, listings):
    # Match each directory entry's actual spelling, including on case-insensitive hosts.
    candidates = []
    for parts in [(*logical[:-1], logical[-1] + ".vast"), (*logical, "mod.vast")]:
        path = base.joinpath(*parts)
        try:
            mode = path.stat().st_mode
        except (FileNotFoundError, NotADirectoryError):
            continue
        if stat.S_ISDIR(mode):
            continue
        parent = base
        for part in parts:
            if parent not in listings:
                with os.scandir(parent) as entries:
                    listings[parent] = names.intersection(entry.name for entry in entries)
            if part not in listings[parent]:
                break
            parent /= part
        else:
            candidates.append(path)
    require(len(candidates) == 1, "external module requires one exactly spelled source file")
    return candidates[0].resolve(strict=True)


def check_module_files(package, root, directory, prefix, files, offsets, claimed, locations):
    # Lean checks each mod declaration against its tokens. An inline span covers
    # just 'mod'. An external span extends through its semicolon. Reconstruct the
    # loader's depth-first file order, keeping separate occurrences of aliased paths.
    owners = {}
    sites = defaultdict(list)
    external = defaultdict(list)
    names = {"mod.vast"}
    for module in sorted(package["modules"], key=lambda m: len(m["path"])):
        logical = tuple(module["path"])
        span = module["span"]
        require(logical not in owners, "duplicate module path")
        if not logical:
            owners[()] = ()
            sites[()].append(span)
            continue
        require(logical[:-1] in owners and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", logical[-1]),
                "invalid declared module path")
        names.add(logical[-1])
        host = owners[logical[:-1]]
        sites[host].append(span)
        if span["end"] - span["start"] == len("mod"):
            owners[logical] = host
        else:
            owners[logical] = logical
            names.add(logical[-1] + ".vast")
            external[host].append((span["start"], logical))

    require(() in owners, "missing package root module")
    first = bisect_right(offsets, sites[()][0]["start"]) - 1
    index = first
    listings = {}
    pending = [()]
    while pending:
        logical = pending.pop()
        path = resolve_module(root.parent, logical, names, listings) if logical else root
        require(path.is_relative_to(directory) and path.suffix == ".vast",
                "module file outside package or invalid extension")
        label = os.fsencode(prefix) + os.fsencode(path.relative_to(directory))
        require(0 <= index < len(files) and index not in claimed and files[index][0] == label,
                "module path differs from its physical source")
        claimed.add(index)
        compare_file(path, files[index][2], 0)
        locations[index] = path
        start = offsets[index]
        end = offsets[index + 1] - 1 if index + 1 < len(files) else start + len(files[index][2].encode())
        require(all(start <= s["start"] <= s["end"] <= end for s in sites[logical]),
                "module declaration lies outside its declaring file")
        pending.extend(child for _, child in sorted(external[logical], reverse=True))
        index += 1
    return first


class PackageGraph(NamedTuple):
    file: str
    root: str
    legacy_geometry: bool
    packages: list


class PhysicalInputs(NamedTuple):
    files: list
    entry: int
    graph: PackageGraph
    # The file on disk of each row. A manifest's labels name no location
    # (#1046), so the walk of the manifests records where each row lies.
    locations: list


def compare_file(path, text, total):
    """Compare every byte of an open regular file with the wire text."""
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK), "rb") as stream:
        info = os.fstat(stream.fileno())
        require(stat.S_ISREG(info.st_mode), "expected regular compilation input")
        limit = min(16 * 1024**2, 64 * 1024**2 - total)
        require(info.st_size <= limit, "physical source byte limit exceeded")
        # A slice has at most 64 KiB of UTF-8. Keep the verified wire string
        # as the file text after comparing every byte with its open descriptor.
        seen = 0
        for start in range(0, len(text), 16384):
            part = text[start:start + 16384].encode("utf-8")
            seen += len(part)
            require(seen <= info.st_size and stream.read(len(part)) == part,
                    "source bytes changed during certificate preparation")
        require(seen == info.st_size and not stream.read(1), "source size changed during certificate preparation")
    return seen


def disk_label(path):
    """The label that the manifest at path gives its package, or None.

    It only names the cause of a mismatch; compare_file decides acceptance."""
    try:
        with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK), "rb") as stream:
            info = os.fstat(stream.fileno())
            if not stat.S_ISREG(info.st_mode) or info.st_size > 16 * 1024**2:
                return None
            text = stream.read(16 * 1024**2).decode("utf-8")
        metadata = tomllib.loads(text.removeprefix("\ufeff")).get("package")
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError):
        return None
    if not isinstance(metadata, dict):
        return None
    name, version = metadata.get("name"), metadata.get("version")
    if not isinstance(name, str) or not isinstance(version, str):
        return None
    return f"{name}@{version}/Vastitas.toml"


def check_manifest_inputs(wire, manifest, files, entry, locations):
    """Follow the paths declared by the physical TOML files from the user's root.

    The request names each manifest name@version/Vastitas.toml and each module
    file by that prefix and its path in the package (#1046). Each row's text
    equals the file that the manifests lead to, and each label follows from
    the text of its manifest."""
    by_label = {}
    for i, (label, _, _) in enumerate(files):
        by_label.setdefault(label, []).append(i)
    offsets = [offset for _, offset, _ in files]
    claimed = set()
    packages = {p["source"]: p for p in wire["packages"]}
    root = wire["root"]
    require(isinstance(root, str) and len(packages) == len(wire["packages"]),
            "package owners differ from the physical root")
    pending = [(manifest, root, False)]
    owners = {}
    manifest_paths = {}
    ordered = []
    active = set()
    while pending:
        path, label, finished = pending.pop()
        if finished:
            ordered.append(owners[path])
            active.remove(path)
            continue
        require(path not in active, "cyclic manifest dependency")
        if path in owners:
            require(owners[path][0] == label, "manifest and wire dependencies differ")
            continue
        active.add(path)
        rows = by_label.get(os.fsencode(label), [])
        located = manifest_paths.setdefault(label, path)
        require(label in packages and len(rows) == 1 and located == path,
                "missing or duplicate physical package manifest")
        claimed.add(rows[0])
        locations[rows[0]] = path
        package = packages[label]
        # The frontend accepts one UTF-8 BOM at the start of a manifest.
        # Keep the original text in the certificate's physical layout.
        text = files[rows[0]][2]
        try:
            compare_file(path, text, 0)
        except ValueError:
            # Name a wire label that the manifest at this path does not carry.
            found = disk_label(path)
            if found is not None and found != label:
                raise ValueError("manifest and wire package identities differ" if path == manifest
                                 else "manifest and wire dependencies differ") from None
            raise
        doc = tomllib.loads(text.removeprefix("\ufeff"))
        metadata = doc["package"]
        prefix = f"{metadata['name']}@{metadata['version']}/"
        require(metadata["edition"] == "2026" and all(metadata[key] == package[key]
                for key in ("name", "version", "edition")) and label == prefix + "Vastitas.toml",
                "manifest and wire package identities differ")
        module = (path.parent / metadata["root"]).resolve(strict=True)
        first = check_module_files(package, module, path.parent, prefix, files, offsets, claimed, locations)
        if path == manifest:
            require(first == entry, "manifest and physical entry differ")
        targets = {alias: (path.parent / dep["path"] / "Vastitas.toml").resolve(strict=True)
                   for alias, dep in doc.get("dependencies", {}).items()}
        # Each edge names its target's label; the target's own manifest text
        # confirms that label when it is visited.
        edges = [(e["alias"], e["target"]) for e in package["dependencies"]]
        require(all(isinstance(alias, str) and isinstance(target, str) for alias, target in edges)
                and [alias for alias, _ in edges] == sorted(targets),
                "manifest and wire dependencies differ")
        owners[path] = (label, metadata["name"], metadata["version"], edges)
        pending.append((path, label, True))
        pending.extend((targets[alias], target, False) for alias, target in reversed(edges))
    require(list(packages) == [owner[0] for owner in ordered], "wire differs from manifest dependency order")
    require(len(claimed) == len(files), "physical input has no declaring manifest or module")
    return PackageGraph(root, root, wire.get("legacy_geometry", False), ordered)


def read_sources(wire, source, flat_names):
    """Build the expected layout from disk, independently of the modeled graph."""
    root = wire["root_source"]
    rows = root.get("files", [{"path": wire["file"], "offset": 0}])
    require(0 < len(rows) <= MAX_PHYSICAL_INPUTS, "invalid physical input count")
    names = [os.fsencode(row["path"]) if isinstance(row["path"], str) else bytes(row["path"]) for row in rows]
    if flat_names is not None:
        require(names == list(map(os.fsencode, flat_names)), "physical inputs differ from command arguments")
    else:
        require(names and isinstance(wire["root"], str) and names[0] == os.fsencode(wire["root"]),
                "expected the named root manifest")
    files = []
    locations = []
    offset = total = 0
    entry = None
    for name, row in zip(names, rows, strict=True):
        require(row["offset"] == offset, "physical source offset differs from current files")
        if offset == root["offset"]:
            entry = len(files)
            text = root["text"]
        else:
            text = row["text"]
        require(isinstance(text, str), "expected UTF-8 source text")
        # A flat name is a path. A manifest's labels name no location, so
        # check_manifest_inputs compares each text with the file that the
        # manifests lead to (#1046).
        if flat_names is not None:
            locations.append(source.parent / os.fsdecode(name))
            seen = compare_file(locations[-1], text, total)
        else:
            locations.append(None)
            seen = len(text.encode("utf-8"))
            require(seen <= min(16 * 1024**2, 64 * 1024**2 - total), "physical source byte limit exceeded")
        files.append((name, offset, text))
        total += seen
        offset += seen + 1
    require(entry is not None, "missing physical entry")
    if flat_names is None:
        graph = check_manifest_inputs(wire, source, files, entry, locations)
    else:
        require(entry == 0, "flat entry must be the first input")
        owner = "vastitas:compat:flat"
        graph = PackageGraph(os.fsencode(flat_names[0]).decode("utf-8", errors="replace"), owner, True,
                             [(owner, "legacy_flat", "1.0.0", [])])
    return PhysicalInputs(files, entry, graph, locations)


def sized_text_batches(texts, source_texts):
    """Yield topologically ordered definitions. Reuse equal leaves and joins."""
    leaves, joins = {}, {}
    scanner = "VastitasOracle.CertificatePublicSource"
    has_scans = bool(texts.keys() & source_texts.keys())
    lines = [UNPACK_CHARS, """def sizedLiteral (s : String) (cs : List Char) (spelling : s = String.ofList cs) :
    {t : String // t.utf8ByteSize = (cs.map Char.utf8Size).sum} := ⟨s, by
  subst s
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [← List.singleton_append, String.ofList_append, String.utf8ByteSize_append,
      ← String.singleton_eq_ofList, String.utf8ByteSize_singleton, ih]
    rfl⟩

def appendSizedText {m n : Nat}
    (a : {s : String // s.utf8ByteSize = m}) (b : {s : String // s.utf8ByteSize = n}) :
    {s : String // s.utf8ByteSize = m + n} :=
  ⟨a.val ++ b.val, by rw [String.utf8ByteSize_append, a.property, b.property]⟩"""]
    if has_scans:
        lines.append(f"""structure CheckedSizedText (n : Nat) (first last : List Char) where
  sized : {{s : String // s.utf8ByteSize = n}}
  checked : {scanner}.Checked sized.val first last

def checkedSizedLiteral (s : String) (cs : List Char) (spelling : s = String.ofList cs)
    (scanned : {scanner}.clear cs = true) :
    CheckedSizedText (cs.map Char.utf8Size).sum (cs.take 8) (cs.reverse.take 8) :=
  ⟨sizedLiteral s cs spelling, {scanner}.leaf spelling scanned⟩

def appendCheckedSizedText {{m n : Nat}} {{af al bf bl : List Char}}
    (a : CheckedSizedText m af al) (b : CheckedSizedText n bf bl)
    (boundary : {scanner}.clear (al.reverse ++ bf) = true) :
    CheckedSizedText (m + n) ((af ++ bf).take 8) ((bl ++ al).take 8) :=
  ⟨appendSizedText a.sized b.sized, {scanner}.append a.checked b.checked boundary⟩""")

    def define(size, term, first, last):
        name = f"part{len(leaves) + len(joins)}"
        if scanning:
            kind = f"CheckedSizedText {size} {chars_literal(first)} {chars_literal(last[::-1])}"
            sized = f"{name}.sized"
        else:
            kind = f"{{s : String // s.utf8ByteSize = {size}}}"
            sized = name
        lines.append(f"def {name} : {kind} := {term}")
        return name, sized, size, first, last

    def leaf(chunk):
        if chunk not in leaves:
            literal, characters = official.lean_string(chunk), packed_chars(chunk)
            args = f"{literal} {characters} (by with_unfolding_all rfl)"
            if scanning:
                term = f"checkedSizedLiteral {args} (by decide)"
            else:
                term = f"sizedLiteral {args}"
            leaves[chunk] = define(len(chunk.encode("utf-8")), term, chunk[:WINDOW], chunk[-WINDOW:])
        return leaves[chunk]

    def join(left, right):
        left_name, left_sized, a, left_first, left_last = left
        right_name, right_sized, b, right_first, right_last = right
        key = left_name, right_name
        if key not in joins:
            if scanning:
                term = f"appendCheckedSizedText {left_name} {right_name} (by decide)"
            else:
                term = f"appendSizedText {left_sized} {right_sized}"
            joins[key] = define(a + b, term, (left_first + right_first)[:WINDOW], (left_last + right_last)[-WINDOW:])
        return joins[key]

    # Visit scanned text first so any chunk also used by a manifest still has
    # its scan proof. The manifest itself may contain scanner triggers.
    for value in sorted(texts, key=lambda text: text not in source_texts):
        scanning = value in source_texts
        for root, sized, _, _, _ in sized_nodes(value, leaf, join):
            if len(lines) >= TEXT_NODES_PER_MODULE:
                yield "\n".join(lines)
                lines.clear()
        lines.append(f"def {texts[value]} := {sized}")
        if scanning:
            lines.append(f"theorem sourceQuiet{source_texts[value]} : "
                         f"AssemblyText.mayHaveExactHeaders {texts[value]}.val = false "
                         f":= {scanner}.noExactHeaders {root}.checked")
        if len(lines) >= TEXT_NODES_PER_MODULE:
            yield "\n".join(lines)
            lines.clear()
    if texts and lines:
        yield "\n".join(lines)


# Elaboration retains the current module's declarations until the worker exits.
# Keep file rows in bounded modules and compose their proofs in source order.
ROWS_PER_MODULE = 128
PACKAGE_ROWS_PER_MODULE = 16
MANIFEST_PROOF = "VastitasOracle.CertificateManifests"


def manifest_keys(owners, rows, quote, root, entry):
    """Bind each UTF-8 label to its full base-256 numeral and track every insertion."""
    labels = dict.fromkeys(chain(owners, (row["path"] for row in rows if isinstance(row["path"], str))))
    indices = {path: i for i, path in enumerate(labels)}
    definitions = []
    parts = {}

    def path_part(value):
        if value not in parts:
            if len(value) <= LITERAL_LEAF_CHARS:
                term = f"⟨{official.lean_string(value)}, by with_unfolding_all rfl⟩"
            else:
                middle = len(value) // 2
                term = f"{MANIFEST_PROOF}.appendPath {path_part(value[:middle])} {path_part(value[middle:])}"
            name = f"pathPart{len(parts)}"
            parts[value] = name
            definitions.append(f"def {name} : {MANIFEST_PROOF}.PathPart := {term}")
        return parts[value]

    for i, path in enumerate(labels):
        part = path_part(path)
        numeral = "0x01" + path.encode("utf-8")[::-1].hex()
        label = quote(path)
        definitions.append(f"def label{i} : Nat := {numeral}\n"
                           f"theorem pathKey{i} : {MANIFEST_PROOF}.key {label} = label{i} := by rfl\n"
                           f"theorem pathValid{i} : ({label}.isEmpty || {label}.toUTF8.data.contains 0) = false := "
                           f"{part}.property")
    definitions.append("def names0 : PhysicalSources.ManifestSet := {}\n"
                       "def keys0 : Std.TreeSet Nat := {}\n"
                       f"theorem tracked0 : {MANIFEST_PROOF}.Tracks names0 keys0 := {MANIFEST_PROOF}.empty")
    _, base, text = entry
    read = f"VastitasOracle.CertificatePackages.manifestOwnerStep {quote(root)} {base} {len(text.encode('utf-8'))}"
    for i, owner in enumerate(owners):
        label = indices[owner]
        definitions.append(f"def names{i+1} := names{i}.insert {quote(owner)}\n"
                           f"def keys{i+1} := keys{i}.insert label{label}\n"
                           f"theorem tracked{i+1} : {MANIFEST_PROOF}.Tracks names{i+1} keys{i+1} := "
                           f"{MANIFEST_PROOF}.insert tracked{i} pathKey{label}\n"
                           f"theorem manifestInsert{i} : {read} names{i} capturedPackage{i} = .ok names{i+1} := "
                           "by with_unfolding_all rfl")
        end = i + 1
        if end % PACKAGE_ROWS_PER_MODULE == 0 or end == len(owners):
            start = i // PACKAGE_ROWS_PER_MODULE * PACKAGE_ROWS_PER_MODULE
            prefix = "".join(f"capturedPackage{j} :: " for j in range(start, end))
            steps = "".join(f"VastitasOracle.CertificatePackages.manifestCons manifestInsert{j} (" for j in range(start, end))
            definitions.append(f"def manifestRows{start} (tail : List Json) := {prefix}tail\n"
                               f"theorem manifestScan{start} {{tail : List Json}} {{last : PhysicalSources.ManifestSet}} "
                               f"(rest : tail.foldlM ({read}) names{end} = .ok last) :\n"
                               f"    (manifestRows{start} tail).foldlM ({read}) names{start} = .ok last :=\n"
                               f"  {steps}rest{')' * (end-start)}")
    return definitions, indices


def physical_proof(wire, inputs, quote, physical, sized_texts, key_facts):
    """Construct an exact transition for each file and compose bounded runs."""
    statement = "theorem physicalInputs : PhysicalSources.layout wire = .ok sources := by"
    rows = wire["root_source"].get("files")
    if rows is None:
        [(_, _, text)] = inputs.files
        if text in sized_texts:
            size = len(text.encode("utf-8"))
            proof = (f"  exact VastitasOracle.CertificatePackages.flatSingleLayout wire "
                     f"{quote(inputs.graph.file)} {quote(text)} {size} rfl rfl rfl "
                     f"(by with_unfolding_all rfl) {sized_texts[text]}.property (by decide)")
        else:
            proof = "  with_unfolding_all rfl"
        return [], "", f"#[{', '.join(physical)}]", statement + "\n" + proof
    flat = inputs.graph.root == "vastitas:compat:flat"
    owners = [] if flat else [p[0] for p in inputs.graph.packages]
    batch_size = PACKAGE_ROWS_PER_MODULE if key_facts else ROWS_PER_MODULE
    manifests = f"([{', '.join(map(quote, owners))}] : List String).foldl (fun s n => s.insert n) {{}}"
    tracked = f"tracked{len(owners)}"
    tracked_missing = tracked
    missing_keys = f"keys{len(owners)}"
    if key_facts:
        manifests = f"names{len(owners)}"
    table = (f"⟨{quote(inputs.graph.file)}, {quote(inputs.graph.root)}, {natural(inputs.files[inputs.entry][1])}, "
             f"{quote(inputs.files[inputs.entry][2])}, {len(rows)}, manifestNames⟩")
    lines = ["def expectedFiles0 : Array PhysicalSources.File := #[]",
             f"def manifestNames : PhysicalSources.ManifestSet := {manifests}",
             f"def table : PhysicalSources.Table := {table}",
             "def cursor0 : PhysicalSources.Cursor := {missing := table.manifests}"]
    if key_facts:
        lines.append("theorem fileCount0 : expectedFiles0.size = 0 := rfl")
    names = set(owners)
    entry = "none"
    total = 0
    batches = []
    missing = "table.manifests"
    extent_proofs = {}
    entry_text = inputs.files[inputs.entry][2]
    entry_extent = sized_texts.get(entry_text)
    for i, (row, (label, offset, text)) in enumerate(zip(rows, inputs.files, strict=True)):
        lines.append(f"def expectedFiles{i+1} := expectedFiles{i}.push {physical[i]}")
        if key_facts and i < inputs.entry:
            lines.append(f"theorem fileCount{i+1} : expectedFiles{i+1}.size = {i+1} := by "
                         f"simp only [expectedFiles{i+1}, Array.size_push, fileCount{i}]")
        name = os.fsdecode(label)
        previous_tracking = tracked_missing
        if name in names:
            # The manifest's module names its file by this record, so the
            # checkers compare records, never two arrays of different length,
            # when they check the manifest's row (#1039).
            lines.append(f"abbrev manifestFile{i+1} : PhysicalSources.File := {physical[i]}")
            lines.append(f"def missing{i+1} := {missing}.erase {quote(name)}")
            missing = f"missing{i+1}"
            if key_facts:
                tracked_missing = f"trackedMissing{i+1}"
                lines.append(f"def missingKeys{i+1} := {missing_keys}.erase label{key_facts[name]}")
                missing_keys = f"missingKeys{i+1}"
                lines.append(f"theorem {tracked_missing} : {MANIFEST_PROOF}.Tracks {missing} {missing_keys} := "
                             f"{MANIFEST_PROOF}.erase {previous_tracking} pathKey{key_facts[name]}")
        # Only the exact canonical wire shape can use the shared decoder proof.
        # Build the JSON from the captured wire and the output cursor from disk.
        flat_library = (flat and i != inputs.entry and set(row) == {"offset", "path", "text"}
                        and isinstance(row["path"], str))
        size = len(text.encode("utf-8"))
        if (flat and i == inputs.entry == 0 and entry_extent and set(row) == {"offset", "path"}
                and row["offset"] == 0 and isinstance(row["path"], str)):
            row_term = f"VastitasOracle.CertificatePackages.flatEntryRow {quote(row['path'])}"
            proof = (f"VastitasOracle.CertificatePackages.flatEntryStep table.filename table.entryText "
                     f"table.count {size} {entry_extent}.property rfl (by with_unfolding_all rfl) (by decide)")
        elif (not flat and i == inputs.entry and (entry_extent or key_facts) and set(row) == {"offset", "path"}
              and isinstance(row["path"], str)):
            wire_path = quote(row["path"])
            extent = f"{entry_extent}.property" if entry_extent else "(by with_unfolding_all rfl)"
            ordinary = (f"(({MANIFEST_PROOF}.contains {tracked} pathKey{key_facts[row['path']]}).trans (by decide))"
                        if key_facts else "(by with_unfolding_all rfl)")
            after_root = f"(by simp only [expectedFiles{i}, Array.isEmpty_push])" if key_facts and i else "rfl"
            valid_path = f"pathValid{key_facts[row['path']]}" if key_facts else "(by with_unfolding_all rfl)"
            row_term = f"VastitasOracle.CertificatePackages.entryRow {natural(row['offset'])} {wire_path}"
            proof = (f"VastitasOracle.CertificatePackages.packageEntryStep table.root {wire_path} table.entryText "
                     f"table.count table.base {total} {size} expectedFiles{i} cursor{i}.entry "
                     f"table.manifests cursor{i}.missing {extent} "
                     f"rfl {ordinary} (by decide) {after_root} {valid_path} (by decide)")
            if key_facts:
                proof = f"by\n  have step := {proof}\n  rw [fileCount{i}] at step\n  with_unfolding_all exact step"
        elif flat_library:
            if text not in extent_proofs:
                extent_proofs[text] = f"fileExtent{i}"
                extent = (sized_texts[text] + ".property" if text in sized_texts else "by with_unfolding_all rfl")
                lines.append(f"theorem fileExtent{i} : {quote(text)}.utf8ByteSize = {size} := {extent}")
            wire_path = quote(row["path"])
            row_term = (f"VastitasOracle.CertificatePackages.flatLibraryRow {natural(row['offset'])} "
                        f"{wire_path} {quote(row['text'])}")
            proof = (f"VastitasOracle.CertificatePackages.flatLibraryStep table.filename table.entryText "
                     f"{wire_path} {quote(text)} table.count table.base "
                     f"{natural(offset)} {total} {size} expectedFiles{i} cursor{i}.entry {extent_proofs[text]} "
                     "rfl rfl (by with_unfolding_all rfl) rfl")
        elif i != inputs.entry and set(row) == {"offset", "path", "text"}:
            raw = official.json_term(row["path"], quote)
            wire_text = quote(row["text"])
            row_term = (f"VastitasOracle.CertificatePackages.fileRow {natural(row['offset'])} "
                        f"({raw}) {wire_text}")
            extent = (sized_texts[text] + ".property" if text in sized_texts else "(by with_unfolding_all rfl)")
            # Equal contents share a binding. Keep distinct long strings closed on a mismatch.
            if key_facts and isinstance(row["path"], str):
                fact = f"pathKey{key_facts[row['path']]}"
                role = "true" if name in names else "false"
                known = f"(({MANIFEST_PROOF}.contains {tracked} {fact}).trans (by decide))"
                fresh = (f"(fun _ => ({MANIFEST_PROOF}.contains {previous_tracking} {fact}).trans (by decide))"
                         if name in names else "(by decide)")
                first = (f"(by simp only [cursor{i}, expectedFiles{i}, Array.isEmpty_push, Bool.false_and])"
                         if i else "(by with_unfolding_all rfl)")
                proof = (f"VastitasOracle.CertificatePackages.namedPackageFileStep table cursor{i} {quote(row['path'])} "
                         f"{wire_text} {quote(text)} {size} {role} (by with_reducible rfl) rfl {extent} (by decide) "
                         f"pathValid{key_facts[row['path']]} {known} {fresh} (by decide) {first}")
            else:
                proof = (f"VastitasOracle.CertificatePackages.nonEntryFileStep table cursor{i} ({raw}) "
                         f"({physical[i]} : PhysicalSources.File).path {wire_text} {quote(text)} {missing} {size} "
                         f"(by with_reducible rfl) rfl {extent} (by decide) (by with_unfolding_all rfl)")
        else:
            row_term = official.json_term(row, quote)
            proof = "by with_unfolding_all rfl"
        lines.append(f"def row{i} : Json := {row_term}")
        if i == inputs.entry:
            entry = f"some {i}"
        total += size
        lines.extend([
            f"def cursor{i+1} : PhysicalSources.Cursor := "
            f"⟨expectedFiles{i+1}, {offset+size+1}, {total}, {entry}, {missing}⟩",
            f"theorem rowStep{i} : table.step cursor{i} row{i} = .ok cursor{i+1} := {proof}",
        ])
        end = i + 1
        if end % batch_size == 0 or end == len(rows):
            start = len(batches) * batch_size
            prefix = "".join(f"row{j} :: " for j in range(start, end))
            steps = "".join(f"VastitasOracle.CertificatePackages.prepend_row rowStep{j} (" for j in range(start, end))
            lines.extend([
                f"def rowsFrom{start} (tail : List Json) := {prefix}tail",
                f"theorem scanFrom{start} {{tail : List Json}} {{last : PhysicalSources.Cursor}}",
                f"    (h : tail.foldlM table.step cursor{end} = .ok last) :",
                f"    (rowsFrom{start} tail).foldlM table.step cursor{start} = .ok last :=",
                "  " + steps + "h" + ")" * (end-start),
            ])
            batches.append("\n".join(lines))
            lines = []
    starts = range(0, len(rows), batch_size)
    data = "".join(f"rowsFrom{start} (" for start in starts) + "[]" + ")" * len(starts)
    scan = "".join(f"scanFrom{start} (" for start in starts) + "by rfl" + ")" * len(starts)
    prepare = "by with_unfolding_all rfl"
    if flat and entry_extent:
        size = len(entry_text.encode("utf-8"))
        prepare = (f"VastitasOracle.CertificatePackages.flatTableHeader wire table.filename table.entryText "
                   f"rows table.count {size} rfl rfl rfl {entry_extent}.property (by decide) rfl "
                   "(by decide) (by decide)")
    elif entry_extent or key_facts:
        size = len(entry_text.encode("utf-8"))
        extent = f"{entry_extent}.property" if entry_extent else "(by with_unfolding_all rfl)"
        checked = "(by with_unfolding_all rfl)"
        if key_facts:
            blocks = range(0, len(owners), PACKAGE_ROWS_PER_MODULE)
            wire_rows = "".join(f"manifestRows{start} (" for start in blocks) + "[]" + ")" * len(blocks)
            receipts = "".join(f"manifestScan{start} (" for start in blocks) + "by rfl" + ")" * len(blocks)
            checked = (f"(by rw [VastitasOracle.CertificatePackages.manifestFold (rows := {wire_rows}) "
                       f"_ _ _ (by with_unfolding_all rfl)]; exact {receipts})")
        prepare = (f"VastitasOracle.CertificatePackages.packageTableHeader wire table.root table.entryText "
                   f"table.base {size} rows table.manifests rfl rfl rfl rfl {extent} "
                   f"(by decide) (by decide) (by decide) (by decide) {checked}")
    if key_facts:
        finish = (f"  · exact VastitasOracle.CertificatePackages.finishWithEmptyManifests "
                  f"({MANIFEST_PROOF}.isEmpty {tracked_missing} (by decide))")
    elif flat:
        finish = "  · rfl"
    else:
        # Labels name@version/Vastitas.toml often have one length, and the
        # manifest set then compares their bytes, which rfl does not unfold (#1046).
        finish = "  · with_unfolding_all rfl"
    evidence = "\n".join([
        f"theorem prepared : PhysicalSources.prepare wire = .ok (.inr (table, rows)) := {prepare}",
        statement,
        f"  apply VastitasOracle.CertificatePackages.table_layout prepared (last := cursor{len(rows)})",
        f"  · exact {scan}",
        finish,
    ])
    return batches, f"def rows : Array Json := ({data}).toArray", f"expectedFiles{len(rows)}", evidence


def physical_wire(wire, quote, package_rows=()):
    # Reuse the exact checked rows, preserving every other field of both
    # objects. Each package is the row the source modules declare, so the
    # authority spells no second copy of the functions (#1061).
    rows = list(package_rows) or [f"Source.packageRow{i}" for i in range(len(wire["packages"]))]
    replacements = {"packages": ".arr #[" + ", ".join(rows) + "]"}
    if "files" in wire["root_source"]:
        replacements["root_source"] = json_object(wire["root_source"], {"files": ".arr rows"}, quote)
    return json_object(wire, replacements, quote)


def package_projections(packages, graph_rows):
    """Check each captured JSON row against its decoded package and each physical owner against its metadata."""
    definitions, wire_rows, owners = [], [], []
    for i, (_, graph_row) in enumerate(zip(packages, graph_rows, strict=True)):
        wire_name, owner = f"capturedPackage{i}", f"physicalOwner{i}"
        value = f"Source.packageValue{i}"
        definitions.append(f"def {wire_name} : Json := Source.packageRow{i}\n"
                           f"theorem samePackage{i} : {wire_name} = Source.packageRow{i} := by with_unfolding_all rfl\n"
                           f"def {owner} : Namespace.PackageId × List (String × String) := {graph_row}\n"
                           f"theorem sameOwner{i} : ({value}.id, VastitasOracle.CertificatePackages.edges "
                           f"{value}.dependencies) = {owner} := by with_unfolding_all rfl")
        wire_rows.append(wire_name)
        owners.append(owner)
    return definitions, wire_rows, owners


def nested(items, join):
    """Right-nest `items` with the binary term `join`, such as `a ++ (b ++ c)`."""
    term = items[-1]
    for item in reversed(items[:-1]):
        term = join(item, term)
    return term


def function_sections(lines, count, heading="; boxed ("):
    """Split printed body lines into the prelude, one section per function and
    `main`, where the kernel's reader splits them. A function starts with the
    comment `heading`."""
    starts = [i for i, line in enumerate(lines) if line.startswith(heading)]
    mains = [i for i, line in enumerate(lines) if line == "define i32 @main() {"]
    require(len(starts) == count and len(mains) == 1 and (not starts or mains[0] > starts[-1]),
            "unexpected boxed function lines")
    bounds = [*starts, mains[0]]
    sections = [lines[a:b] for a, b in zip(bounds, bounds[1:])]
    return lines[:bounds[0]], sections, lines[mains[0]:]


def table_sections(prelude, count):
    """Split the prelude of a control-flow module into its declarations and one
    section per finite table."""
    starts = [i for i, line in enumerate(prelude) if line.startswith("; table ")]
    require(len(starts) == count, "unexpected finite table lines")
    bounds = [*starts, len(prelude)]
    return prelude[:bounds[0]], [prelude[a:b] for a, b in zip(bounds, bounds[1:])]


def step_sections(lines, count):
    """Split the printed body lines of a storage module with `count` steps into
    the prelude, one section per step and the exits."""
    bounds = []
    for step in range(count + 1):
        found = [i for i, line in enumerate(lines) if line == f"next{step}:"]
        require(len(found) == 1, "unexpected storage step lines")
        bounds.append(found[0])
    require(all(a < b for a, b in zip(bounds, bounds[1:])), "unexpected storage step lines")
    sections = [lines[a:b] for a, b in zip(bounds, bounds[1:])]
    return lines[:bounds[0]], sections, lines[bounds[count]:]


def line_chunks(sections, budget=LINE_CHUNK_BYTES):
    """Consecutive sections whose printed lines fill at most `budget` bytes; a
    longer section forms a chunk alone."""
    chunks, pending, size = [], [], 0
    for index, section in enumerate(sections):
        length = sum(len(line.encode()) + 1 for line in section)
        if pending and size + length > budget:
            chunks.append(pending)
            pending, size = [], 0
        pending.append(index)
        size += length
    if pending:
        chunks.append(pending)
    return chunks


def printed_function(chunk, index, f, lines):
    """Check one long function in pieces. The kernel reassembles all lines,
    including the releases in reverse order, and compares the LLVM section."""
    args = ", ".join(KINDS[k] for k in f["params"])
    result, slot = KINDS[f["result"]], natural(f["slot"])
    pieces, proofs = [], []
    for j, offset in enumerate(range(0, len(f["ops"]), OPS_PER_PIECE)):
        steps = ", ".join(map(instruction, f["ops"][offset:offset + OPS_PER_PIECE]))
        start = len(f["params"]) + offset
        key = f"{chunk}_{j}"
        yield f"LLVMOps{key}", (
            f"def ops{key} : List ExactProgram.Instruction := [{steps}]\n"
            f"def piece{key} := kernel_decode% (VastitasOracle.BoxedLines.spell {index} {slot} {start} ops{key})")
        pieces.append(f"ops{key}")
        proofs.append(f"(VastitasOracle.BoxedLines.checked piece{key})")
    require(pieces, "empty split function")
    ops = nested(pieces, lambda a, b: f"{a} ++ ({b})")
    proof = nested(proofs, lambda a, b: f"(VastitasOracle.BoxedLines.append {a} kernel_rfl% {b})")
    yield f"LLVMLines{chunk}", (
        f"def llvmFn{chunk} : ExactProgram.Function := ⟨[{args}], {result}, {ops}, {slot}⟩\n"
        f"def llvmFns{chunk} : List ExactProgram.Function := [llvmFn{chunk}]\n"
        f"def linesChunk{chunk} : List String := boxed_lines% [{lines}]\n"
        f"theorem printedChunk{chunk} : ExactProgram.functionsLines llvmFns{chunk} {index} = linesChunk{chunk} :=\n  "
        f"VastitasOracle.BoxedLines.single (f := llvmFn{chunk}) {proof} kernel_rfl%")


def authority_modules(revision, model, triple, layout, data, sources, source_texts=None):
    # Only closed data is interpolated. All identifiers and proof syntax are fixed.
    strings = {}

    def quote(value):
        if len(value) <= BIND_TEXT_CHARS:
            return official.lean_string(value)
        if value not in strings:
            strings[value] = f"text{len(strings)}"
        return strings[value]

    header_lines = data.split(b"\n", 2)
    require(len(header_lines) == 3, "incomplete printed header")
    header_bytes = list(b"\n".join(header_lines[:2]) + b"\n")
    body = header_lines[2].decode("utf-8").split("\n")
    require(len(body) >= 3 and body[0] == body[-1] == "", "noncanonical body delimiters")
    flow = model.get("kind") == "flow"
    finite = model.get("kind") == "finite"
    require(not finite or len(data) <= FINITE_MODULE_BYTES,
            f"the finite LLVM module exceeds {FINITE_MODULE_BYTES} bytes")
    storage = model.get("kind") == "storage"
    require(not storage or len(data) <= STORAGE_MODULE_BYTES,
            f"the storage LLVM module exceeds {STORAGE_MODULE_BYTES} bytes")
    entry_status = model.get("kind") == "entry"
    dispatch = model.get("kind") == "dispatch"
    require(not dispatch or len(data) <= DISPATCH_MODULE_BYTES,
            f"the dispatch LLVM module exceeds {DISPATCH_MODULE_BYTES} bytes")
    library = model.get("kind") == "library"
    forward = model.get("kind") == "forward"
    lookup = model.get("kind") == "lookup"
    binary = model.get("kind") == "binary"
    # A library without `main` has no integer result.
    no_main = library or forward or lookup or binary
    require(not no_main or len(data) <= LIBRARY_MODULE_BYTES,
            f"the library LLVM module exceeds {LIBRARY_MODULE_BYTES} bytes")
    # These kinds state their module in fields of their own.
    own_module = entry_status or dispatch or no_main
    # Keep LLVM lines as literal strings for direct comparison in the export
    # checker. Source text still uses shared bindings and balanced appends.
    lines = ", ".join(map(official.lean_string, body[1:-1]))
    fields = [(quote(k), 'wire' if k == 'input' else official.json_term(revision[k], quote)) for k in sorted(revision)]
    rev = ", ".join(f"({k}, {v})" for k, v in fields)
    files, entry, graph, _ = sources
    package_rows = []
    for path, name, version, dependencies in graph.packages:
        owner = f"⟨{quote(path)}, {quote(name)}, {quote(version)}⟩"
        edges = ", ".join(f"({quote(alias)}, {quote(target)})" for alias, target in dependencies)
        package_rows.append(f"({owner}, [{edges}])")
    require(type(graph.legacy_geometry) is bool, "invalid compatibility profile")
    package_definitions, captured_rows = [], []
    wire_input = revision["input"]
    if len(graph.packages) > INLINE_PACKAGES:
        package_definitions, captured_rows, package_rows = package_projections(
            wire_input["packages"], package_rows)
    package_graph = f"⟨{quote(graph.file)}, {quote(graph.root)}, {str(graph.legacy_geometry).lower()}, [{', '.join(package_rows)}]⟩"
    physical = []
    for path, offset, text in files:
        try:
            label = quote(path.decode("utf-8")) + ".toUTF8"
        except UnicodeDecodeError:
            label = f"ByteArray.mk #{list(path)}"
        physical.append(f"⟨{label}, {natural(offset)}, {quote(text)}⟩")
    namespace = ("FlowCertificate" if flow else "FiniteCertificate" if finite else
                 "StorageCertificate" if storage else "EntryCertificate" if entry_status else
                 "DispatchCertificate" if dispatch else "LibraryCertificate" if library else
                 "ForwardCertificate" if forward else "LookupCertificate" if lookup else
                 "BinaryCertificate" if binary else "BoxedCertificate")
    functions = []
    # An exit-status entry, a Bool dispatch or a library states its module in
    # fields of its own; its function names only count the printed definitions.
    for f in [] if own_module else model["functions"]:
        if finite:
            functions.append(finite_function(f))
            continue
        if flow:
            blocks = ", ".join(map(flow_block, f["blocks"]))
            functions.append(f"⟨{KINDS[f['result']]}, #[{blocks}]⟩")
            continue
        args = ", ".join(KINDS[k] for k in f["params"])
        steps = ", ".join(map(instruction, f["ops"]))
        functions.append(f"⟨[{args}], {KINDS[f['result']]}, [{steps}], {natural(f['slot'])}⟩")
    outputs = []
    if flow:
        for block, label in model.get("outputs", []):
            require(label is None or type(label) is str, "invalid output label")
            text = "none" if label is None else "some " + official.lean_string(label)
            outputs.append(f"({natural(block)}, {text})")
        tables = [f"⟨[{', '.join(map(natural, dims))}], [{', '.join(map(natural, rows))}]⟩"
                  for dims, rows in model.get("tables", [])]
    wire = physical_wire(wire_input, quote, captured_rows)
    triple_term, layout_term = quote(triple), quote(layout)
    sized_texts = {}
    for _, _, text in files:
        if len(text) > INLINE_TEXT_CHARS:
            sized_texts[text] = f"{strings[text]}Sized"
    owners = [p[0] for p in graph.packages]
    definitions, key_facts = (manifest_keys(owners, revision["input"]["root_source"]["files"], quote, graph.root, files[entry])
                              if len(owners) > INLINE_PACKAGES else ([], {}))
    batches, rows, expected_files, file_evidence = physical_proof(
        revision["input"], sources, quote, physical, sized_texts, key_facts)
    # The public wire, physical manifest set and projection of the decoded
    # package all refer to these paths. Use the decoder's literal spelling
    # so comparing a wide dependency list need not reduce every joined path.
    owner_paths = set(owners) if len(owners) > INLINE_PACKAGES else set()

    def binding(value):
        if value in sized_texts:
            return sized_texts[value] + ".val"
        if value in owner_paths:
            return official.lean_string(value)
        return string_literal(value)

    bindings = "\n".join(f"def {name} : String := {binding(value)}" for value, name in strings.items())
    dependency = ("VastitasOracle.FlowCertificate.Subject" if flow else
                  "VastitasOracle.FiniteCertificate.Subject" if finite else
                  "VastitasOracle.StorageCertificate.Subject" if storage else
                  "VastitasOracle.EntryCertificate.Subject" if entry_status else
                  "VastitasOracle.DispatchCertificate.Subject" if dispatch else
                  "VastitasOracle.LibraryCertificate.Subject" if library else
                  "VastitasOracle.ForwardCertificate.Subject" if forward else
                  "VastitasOracle.LookupCertificate.Subject" if lookup else
                  "VastitasOracle.BinaryCertificate.Subject" if binary else "VastitasOracle.BoxedCertificate")

    def module_source(dependency, body, *extra_imports):
        imports = "\n".join(f"import {name}" for name in (dependency, *extra_imports))
        return f"""{imports}
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
open Lean VastitasKernel VastitasKernel.LLVM VastitasOracle.{namespace}
{body}
end VastitasProof
"""

    # Small packages need a single Lean invocation. At larger sizes each batch
    # imports its predecessor, preserving every checked row in the final export.
    # Only texts without a trigger carry the piecewise scan proof.
    source_texts = {text: ordinal for text, ordinal in (source_texts or {}).items() if source_program.quiet(text)}
    scan_import = ("VastitasOracle.CertificatePublicSource",) if sized_texts.keys() & source_texts.keys() else ()
    for index, batch in enumerate(sized_text_batches(sized_texts, source_texts)):
        name = f"PhysicalText{index}"
        yield name, module_source(dependency, batch, *scan_import)
        dependency = name
        scan_import = ()
    parts = [bindings]
    source_import = ("SourceFields",) if package_definitions else ()
    for start in range(0, len(package_definitions), PACKAGE_ROWS_PER_MODULE):
        parts.extend(package_definitions[start:start + PACKAGE_ROWS_PER_MODULE])
        if len(package_definitions) > PACKAGE_ROWS_PER_MODULE:
            name = f"PackageProjection{start}"
            yield name, module_source(dependency, "\n".join(parts), "SourceFields")
            dependency, parts = name, []
    for start in range(0, len(definitions), PACKAGE_ROWS_PER_MODULE):
        parts.extend(definitions[start:start + PACKAGE_ROWS_PER_MODULE])
        if len(definitions) > PACKAGE_ROWS_PER_MODULE:
            name = f"ManifestKeys{start}"
            yield name, module_source(dependency, "\n".join(parts), *source_import)
            dependency, parts = name, []
    for index, batch in enumerate(batches):
        parts.append(batch)
        if len(batches) > 1:
            name = f"PhysicalBatch{index}"
            yield name, module_source(dependency, "\n".join(parts), *source_import)
            dependency = name
            parts = []
    literal = lambda rows: ", ".join(map(official.lean_string, rows))
    storage_parts = None
    if storage:
        # The steps of a storage module, then one module per chunk of
        # consecutive steps that checks their printed lines.
        ops = [storage_op(op) for op in model["steps"]]
        if ops:
            prelude, sections, closing = step_sections(body[1:-1], len(ops))
            chunks = line_chunks(sections, STORAGE_CHUNK_BYTES)
            all_ops = nested([f"storageOps{c}" for c in range(len(chunks))], lambda a, b: f"{a} ++ ({b})")
            steps = [f"def storageOps{c} : List MidIR.StorageEffects.Op := [{', '.join(ops[i] for i in members)}]"
                     for c, members in enumerate(chunks)]
            steps.append(f"def storagePool : DiagonalConstant.Pool := StorageModule.constantsOf ({all_ops})")
            yield "StorageSteps", module_source(dependency, "\n".join(steps))
            dependency = "StorageSteps"
            for c, members in enumerate(chunks):
                name = f"StorageLines{c}"
                printed_lines = literal([line for i in members for line in sections[i]])
                yield name, module_source(dependency, "\n".join([
                    f"def linesChunk{c} : List String := [{printed_lines}]",
                    f"theorem printedChunk{c} : StorageModule.stepLines storagePool {members[0]} storageOps{c} = "
                    f"linesChunk{c} := kernel_rfl%"]))
                dependency = name
            chunk_lines = nested([f"linesChunk{c}" for c in range(len(chunks))], lambda a, b: f"{a} ++ ({b})")
            chained = nested([f"printedChunk{c}" for c in range(len(chunks))],
                             lambda a, b: f"(VastitasOracle.StorageCertificate.lines_append {a} kernel_rfl% {b})")
            storage_parts = (all_ops, literal(prelude), literal(closing), chunk_lines, chained)
    if flow:
        # The other functions enter the checks of a function through these rows.
        prelude, sections, closing = function_sections(body[1:-1], len(functions), "; flow -> ")
        prelude, table_lines = table_sections(prelude, len(tables))
        yield "LLVMSignatures", module_source(dependency, "\n".join([
            f"def signatures : Array ExactFlow.Signature := #[{', '.join(map(flow_signature, model['functions']))}]",
            f"def outputs : Array (Nat × Option String) := #[{', '.join(outputs)}]"]))
        dependency = "LLVMSignatures"
        append = lambda a, b: f"{a} ++ ({b})"
        table_chunks = line_chunks(table_lines)
        for c, members in enumerate(table_chunks):
            name = f"LLVMTables{c}"
            term = f"ExactFlow.tablesLines llvmTables{c} {members[0]}"
            yield name, module_source(dependency, "\n".join([
                f"def llvmTables{c} : List ExactFlow.FiniteTable := [{', '.join(tables[i] for i in members)}]",
                f"def tablesChunk{c} : List ExactFlow.Line := flow_lines% ({term}) "
                f"[{literal([line for i in members for line in table_lines[i]])}]",
                f"theorem printedTables{c} : {term} = tablesChunk{c} := kernel_rfl%"]))
            dependency = name
        count = range(len(table_chunks))
        rows_term = (nested([f"llvmTables{c}" for c in count], append) if table_chunks
                     else "([] : List ExactFlow.FiniteTable)")
        row_lines = (nested([f"tablesChunk{c}" for c in count], append) if table_chunks
                     else "([] : List ExactFlow.Line)")
        printed_rows = (nested([f"printedTables{c}" for c in count],
                               lambda a, b: f"(VastitasOracle.FlowLines.tables_append {a} kernel_rfl% {b})")
                        if table_chunks else "rfl")
        # The checks of a lookup read the sizes of all tables.
        yield "LLVMTables", module_source(dependency, f"def tables : Array ExactFlow.FiniteTable := ⟨{rows_term}⟩")
        dependency = "LLVMTables"
        chunks = line_chunks(sections)
        for c, members in enumerate(chunks):
            name = f"LLVMLines{c}"
            term = (f"ExactFlow.functionsLines signatures {natural(model['entry'])} outputs "
                    f"llvmFns{c} {members[0]}")
            yield name, module_source(dependency, "\n".join([
                f"def llvmFns{c} : List ExactFlow.Func := [{', '.join(functions[i] for i in members)}]",
                f"def linesChunk{c} : List ExactFlow.Line := flow_lines% ({term}) "
                f"[{literal([line for i in members for line in sections[i]])}]",
                f"theorem printedChunk{c} : {term} = linesChunk{c} := kernel_rfl%",
                f"theorem validChunk{c} : ExactFlow.validFunctions signatures 0 tables llvmFns{c} = true := "
                "kernel_rfl%"]))
            dependency = name
        count = range(len(chunks))
        fns = nested([f"llvmFns{c}" for c in count], append)
        chunk_lines = nested([f"linesChunk{c}" for c in count], append)
        chained = nested([f"printedChunk{c}" for c in count],
                         lambda a, b: f"(VastitasOracle.FlowLines.lines_append {a} kernel_rfl% {b})")
        valid = nested([f"validChunk{c}" for c in count],
                       lambda a, b: f"(VastitasOracle.FlowLines.valid_append {a} {b})")
    if not flow and not finite and not storage and not own_module:
        # Each module checks the printed lines of consecutive functions.
        prelude, sections, closing = function_sections(body[1:-1], len(functions))
        chunks = line_chunks(sections)
        for c, members in enumerate(chunks):
            name = f"LLVMLines{c}"
            printed_lines = ", ".join(official.lean_string(line) for i in members for line in sections[i])
            if len(members) == 1 and len(model["functions"][members[0]]["ops"]) > OPS_PER_PIECE:
                for part, text in printed_function(c, members[0], model["functions"][members[0]], printed_lines):
                    yield part, module_source(dependency, text)
                    dependency = part
                continue
            yield name, module_source(dependency, "\n".join([
                f"def llvmFns{c} : List ExactProgram.Function := [{', '.join(functions[i] for i in members)}]",
                f"def linesChunk{c} : List String := boxed_lines% [{printed_lines}]",
                f"theorem printedChunk{c} : ExactProgram.functionsLines llvmFns{c} {members[0]} = linesChunk{c} := "
                "kernel_rfl%"]))
            dependency = name
        fns = nested([f"llvmFns{c}" for c in range(len(chunks))], lambda a, b: f"{a} ++ ({b})")
        chunk_lines = nested([f"linesChunk{c}" for c in range(len(chunks))], lambda a, b: f"{a} ++ ({b})")
        chained = nested([f"printedChunk{c}" for c in range(len(chunks))],
                         lambda a, b: f"(VastitasOracle.BoxedCertificate.lines_append {a} kernel_rfl% {b})")
    header_theorem = ""
    header_match = "(by with_unfolding_all rfl : ResourceSource.Wire.requestFields wire = _)"
    graph_evidence = "by with_unfolding_all rfl"
    if captured_rows:
        equal_rows = ", ".join(f"samePackage{i}" for i in range(len(captured_rows)))
        equal_owners = ", ".join(f"sameOwner{i}" for i in range(len(captured_rows)))
        flag = str(wire_input.get("legacy_geometry", False)).lower()
        header_evidence = (f"by\n  refine Eq.trans (b := Except.ok (α := ResourceSource.Wire.RequestFields) "
                           f"⟨{quote(wire_input['file'])}, {quote(wire_input['root'])}, "
                           f"{flag}, [{', '.join(captured_rows)}]⟩) ?_ ?_\n  · with_unfolding_all rfl\n"
                           f"  · rw [{equal_rows}] <;> with_unfolding_all rfl")
        header_theorem = ("theorem sameHeader : ResourceSource.Wire.requestFields wire = "
                          f"ResourceSource.Wire.requestFields Source.headerWire := {header_evidence}")
        header_match = "sameHeader"
        graph_evidence = ("by\n  rw [VastitasOracle.CertificatePackages.graph_of_header sameHeader Source.fields]\n"
                          "  unfold VastitasOracle.CertificatePackages.ofProgram Source.raw packages\n"
                          f"  simp only [List.map_cons, List.map_nil, {equal_owners}] <;> with_unfolding_all rfl")
    if library:
        # The kernel compares the printed body lines with these lines.
        code = (f"def code : VastitasKernel.LLVM.ExactLibrary.Code := ⟨header, {library_fields(model)}⟩\n"
                f"def headerBytes : List UInt8 := {header_bytes}\n"
                f"def lines : List String := [{lines}]")
        printed = 'headerBytes ++ ("\\n" ++ String.intercalate "\\n" lines ++ "\\n").toUTF8.data.toList'
    elif forward or lookup or binary:
        # The kernel compares the printed module with these octets directly.
        module, fields = (("ForwardCall.Module", f"⟨{table_fields(model)}⟩") if forward
                          else ("TableSwitch.Module", table_fields(model)) if lookup
                          else ("BinaryTable.Module", binary_fields(model)))
        code = (f"def code : VastitasKernel.LLVM.{module} := ⟨{fields}⟩\n"
                f"def bytes : List UInt8 := {list(data)}")
        printed = "bytes"
    elif entry_status:
        # The kernel compares the printed module with these octets directly.
        code = (f"def code : ExitMain.Module := ⟨header, {status_byte(model['status'])}⟩\n"
                f"def bytes : List UInt8 := {list(data)}")
        printed = "bytes"
    elif dispatch:
        code = (f"def code : DispatchBool.Module := ⟨header, {dispatch_fields(model)}⟩\n"
                f"def bytes : List UInt8 := {list(data)}")
        printed = "bytes"
    elif finite:
        # The kernel compares the printed module with these octets directly.
        code = (f"def code : FiniteModule.Code := ⟨header, [{', '.join(functions)}]⟩\n"
                f"def bytes : List UInt8 := {list(data)}")
        printed = "bytes"
    elif storage:
        checks = (f"theorem statusChecked : code.status = ExitMain.statusOf ({integer(model['value'])} : Int) := "
                  "by decide")
        if storage_parts is None:
            code = (f"def code : StorageModule.Code := ⟨header, [], {natural(model['status'])}⟩\n"
                    f"def headerBytes : List UInt8 := {header_bytes}\n"
                    f"def lines : List String := [{lines}]\n"
                    "theorem linesChecked : code.bodyLines = lines := kernel_rfl%\n"
                    f"{checks}")
        else:
            ops, prelude, closing, chunk_lines, chained = storage_parts
            code = (f"def code : StorageModule.Code := ⟨header, {ops}, {natural(model['status'])}⟩\n"
                    f"def headerBytes : List UInt8 := {header_bytes}\n"
                    f"def linesPrelude : List String := [{prelude}]\n"
                    f"def linesClosing : List String := [{closing}]\n"
                    f"def lines : List String := linesPrelude ++ ({chunk_lines}) ++ linesClosing\n"
                    "theorem linesChecked : code.bodyLines = lines :=\n"
                    f"  VastitasOracle.StorageCertificate.bodyLines_of_parts (ops := {ops}) (pool := storagePool)\n"
                    "    rfl rfl rfl kernel_rfl%\n"
                    f"    {chained} kernel_rfl%\n"
                    f"{checks}")
        printed = 'headerBytes ++ ("\\n" ++ String.intercalate "\\n" lines ++ "\\n").toUTF8.data.toList'
    elif flow:
        # The field before the finite tables lists the calls of indexed primitives.
        # A certified module has none.
        code = (f"def code : ExactFlow.Code := ⟨header, ⟨{fns}⟩, {natural(model['entry'])}, outputs, #[], tables⟩\n"
                f"def headerBytes : List UInt8 := {header_bytes}\n"
                f"def linesPrelude : List ExactFlow.Line := flow_lines% (code.preludeLines) [{literal(prelude)}]\n"
                f"def linesMain : List ExactFlow.Line := flow_lines% (code.mainLines) [{literal(closing)}]\n"
                f"def lines : List ExactFlow.Line := linesPrelude ++ {row_lines} ++ ({chunk_lines}) ++ linesMain\n"
                "theorem signed : code.signatures = signatures := kernel_rfl%\n"
                "theorem linesChecked : code.bodyLines = lines :=\n"
                f"  VastitasOracle.FlowLines.bodyLines_of_parts (ts := {rows_term}) (fs := {fns}) (tables := {row_lines})\n"
                f"    (body := {chunk_lines}) (closing := linesMain) signed rfl rfl kernel_rfl%\n"
                f"    {printed_rows}\n    {chained} kernel_rfl%\n"
                "theorem typed : code.valid = true :=\n"
                f"  VastitasOracle.FlowLines.valid_of_parts (fs := {fns}) signed rfl kernel_rfl%\n    {valid}")
        printed = "LLVM.ExactFlow.assemble headerBytes lines"
    else:
        code = ("def code : VastitasKernel.LLVM.ExactProgram.Code := "
                f"⟨header, ⟨{fns}⟩, {natural(model['entry'])}⟩\n"
                f"def headerBytes : List UInt8 := {header_bytes}\n"
                f"def linesPrelude : List String := [{literal(prelude)}]\n"
                f"def linesMain : List String := [{literal(closing)}]\n"
                f"def lines : List String := linesPrelude ++ ({chunk_lines}) ++ linesMain\n"
                f"theorem linesChecked : code.bodyLines = lines :=\n"
                f"  VastitasOracle.BoxedCertificate.bodyLines_of_parts (fs := {fns}) (prelude := linesPrelude)\n"
                f"    (body := {chunk_lines}) (closing := linesMain) rfl kernel_rfl%\n"
                f"    {chained} kernel_rfl%")
        printed = 'headerBytes ++ ("\\n" ++ String.intercalate "\\n" lines ++ "\\n").toUTF8.data.toList'
    # A library has no integer result, and its subject has no value field.
    if no_main:
        require(model["value"] is None, "a library has no integer result")
        value = ""
    else:
        value = f", {integer(model['value'])}"
    parts.append(f"""{rows}
def wire : Json := {wire}
def revision : Json := Json.mkObj [{rev}]
def sources : PhysicalSources.Layout := ⟨{expected_files}, {natural(entry)}⟩
def packages : VastitasOracle.CertificatePackages.Graph := {package_graph}
def header : TargetHeader := ⟨⟨{triple_term}.toUTF8.data.toList, by decide⟩,
  ⟨{layout_term}.toUTF8.data.toList, by decide⟩⟩
{code}
def subject : Subject := ⟨wire, revision, sources, packages, header, code,
  {printed}{value}⟩
{file_evidence}
{header_theorem}
theorem sourceDecoded : (ResourceSource.Wire.sourceCandidate wire).isOk = true := by
  rw [VastitasOracle.CertificatePackages.candidate_of_header (b := Source.headerWire) {header_match}]
  exact Source.decoded
theorem packageOwners : VastitasOracle.CertificatePackages.read wire = .ok packages := {graph_evidence}
def obligation : Prop := Valid subject
""")
    if namespace == "BoxedCertificate":
        parts.append("""theorem typed : code.valid = true := kernel_rfl%
theorem evaluated : code.entryValue = some subject.value := kernel_rfl%
""")
    yield "Authority", module_source(dependency, "\n".join(parts), "SourceOperators")


def certificate(proof=PROOF, module="Authority", goal="obligation"):
    return f"""import {module}
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
theorem checked : {goal} := {proof}
#print axioms checked
end VastitasProof
"""


def flow_helper_modules(model):
    """The (phase, module, text) of the flow helper module."""
    # The kernel evaluates the calls on the current code, in a separate module.
    # The full declarations and their proofs enter the authenticated export.
    modules = [
        ("evaluation", "FlowEvaluation", "Authority",
         f"theorem evaluated : code.entryValue = some ({integer(model['value'])} : Int) := by decide +kernel"),
    ]
    return [(name, module, f"""import {dependency}
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
{theorem}
end VastitasProof
""") for name, module, dependency, theorem in modules]


def finite_helper_modules(model):
    """The (phase, module, text) of the three finite helper modules."""
    # The kernel checks, runs and prints the module in three modules after Authority.
    # The proofs enter the export, so both checkers repeat each computation.
    status = f"VastitasKernel.LLVM.ExitMain.statusOf ({integer(model['value'])} : Int)"
    modules = [
        ("typing", "FiniteTyping", "Authority", "theorem typed : code.valid = true := by decide +kernel"),
        ("evaluation", "FiniteEvaluation", "FiniteTyping",
         f"theorem evaluated : code.entryStatus = some ({status}).toUInt32 := by decide +kernel"),
        ("printing", "FinitePrinting", "FiniteEvaluation",
         "theorem printed : code.print = subject.bytes := by decide +kernel"),
    ]
    return [(name, module, f"""import {dependency}
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
{theorem}
end VastitasProof
""") for name, module, dependency, theorem in modules]


def storage_helper_modules():
    """The (phase, module, text) of the storage helper module."""
    # The kernel checks the step graph of the module after Authority.
    theorem = ("theorem graphChecked : VastitasKernel.MidIR.StorageEffects.validGraph code.steps = true := "
               "by decide +kernel")
    return [("graph", "StorageGraph", f"""import Authority
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
{theorem}
end VastitasProof
""")]


def entry_helper_modules(model):
    """The (phase, module, text) of the helper module of an exit-status entry
    or a Bool dispatch."""
    # The kernel compares the module's status with the value and prints it after Authority.
    status = f"VastitasKernel.LLVM.ExitMain.statusOf ({integer(model['value'])} : Int)"
    if model.get("kind") == "entry":
        module, evaluated, printed = ("EntryPrinting", f"code.status = {status}",
                                      "VastitasKernel.LLVM.ExitMain.print code")
    else:
        require(model.get("kind") == "dispatch", "expected an exit-status entry or a Bool dispatch")
        module, evaluated, printed = ("DispatchPrinting",
                                      f"VastitasKernel.LLVM.DispatchBool.evaluate code = ({status}).toUInt32",
                                      "VastitasKernel.LLVM.DispatchBool.print code")
    return [("printing", module, f"""import Authority
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
theorem evaluated : {evaluated} := by decide +kernel
theorem printed : {printed} = subject.bytes := by decide +kernel
end VastitasProof
""")]


# The helper module and kernel printer of each table lookup library.
TABLE_PRINTERS = {"forward": ("ForwardPrinting", "ForwardCall"), "lookup": ("LookupPrinting", "TableSwitch"),
                  "binary": ("BinaryPrinting", "BinaryTable")}


def library_helper_modules(model):
    """The (phase, module, text) of the helper module of a library without `main`."""
    # After Authority, the kernel compares the body lines of a boxed exact
    # library or prints a table module.
    kind = model.get("kind")
    require(kind in TABLE_PRINTERS or kind == "library", "expected a library without main")
    if kind == "library":
        module, theorem = ("LibraryPrinting", "theorem linesChecked : "
                           "VastitasOracle.LibraryCertificate.libraryLines code = lines := by decide +kernel")
    else:
        module, printer = TABLE_PRINTERS[kind]
        theorem = f"theorem printed : VastitasKernel.LLVM.{printer}.print code = subject.bytes := by decide +kernel"
    return [("printing", module, f"""import Authority
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
{theorem}
end VastitasProof
""")]


# The model kinds of libraries without `main`.
NO_MAIN = ("library", "forward", "lookup", "binary")


def helper_modules(model):
    """The helper modules of a flow, finite, storage, entry, dispatch or library model, or none."""
    kind = model.get("kind")
    return (flow_helper_modules(model) if kind == "flow" else finite_helper_modules(model) if kind == "finite"
            else storage_helper_modules() if kind == "storage"
            else entry_helper_modules(model) if kind in ("entry", "dispatch")
            else library_helper_modules(model) if kind in NO_MAIN else [])


def snapshot(candidate, authority_path, destination):
    """Compare the private authority in full, then extend it with the candidate's proof."""
    digest = hashlib.sha256()
    with os.fdopen(os.open(candidate, os.O_RDONLY | os.O_NONBLOCK), "rb") as src, authority_path.open("r+b", buffering=0) as image:
        info = os.fstat(src.fileno())
        prefix_size = os.fstat(image.fileno()).st_size
        require(stat.S_ISREG(info.st_mode) and info.st_size <= fast.MAX_EXPORT,
                "expected bounded regular certificate with a proof suffix")
        require(info.st_size >= prefix_size, "declaration environment differs from current input: incomplete prefix")
        while expected := image.read(fast.CHUNK):
            require(src.read(len(expected)) == expected, "declaration environment differs from current input")
            digest.update(expected)
        require(info.st_size > prefix_size, "expected a certificate with a proof suffix")
        total = prefix_size
        try:
            while block := src.read(fast.CHUNK):
                total += len(block)
                require(total <= info.st_size, "certificate grew during snapshot")
                digest.update(block)
                require(image.write(block) == len(block), "incomplete private certificate write")
            require(total == info.st_size, "truncated certificate")
            # Both names are in the verifier's private directory. The caller
            # drops the authority name before launching the independent checker.
            os.link(authority_path, destination)
        except BaseException:
            image.truncate(prefix_size)
            raise
    return {"bytes": total, "sha256": digest.hexdigest()}


def private_file_bytes(work):
    """Logical bytes in regular files at this checkpoint, counting hard links once."""
    seen = set()
    total = 0
    for path in work.iterdir():
        info = path.lstat()
        identity = (info.st_dev, info.st_ino)
        if stat.S_ISREG(info.st_mode) and identity not in seen:
            seen.add(identity)
            total += info.st_size
    return total


def environment(work, prefix):
    search = [work, ROOT / "lean/.lake/build/lib/lean", ROOT / "lean-kernel/.lake/build/lib/lean", prefix / "lib/lean"]
    return official.proof_environment(prefix, *search)


def verify(args, work, report):
    prefix = fast.pinned_lean("leanchecker") if args.mode == "official" else fast.pinned_tools()
    lean = lean_command(prefix, args.memory)
    report["lean_memory_limit_mib"] = args.memory
    env = environment(work, prefix)
    reduction = official.load_reduction()

    def phase(name, command, output=None, *, run_from=None, timeout=None):
        result = reduction.measure(list(map(str, command)), work, env, name, timeout or args.timeout,
                                   stdout=output, run_from=run_from)
        report["phases"].append(result)
        if result["status"] != "passed":
            logs = (work / (name + ".stderr")).read_text(errors="replace")
            if output is None:
                logs += (work / (name + ".stdout")).read_text(errors="replace")
            reason = "wall-time limit exceeded" if result["timed_out"] else logs[:1200].strip() or f"exit {result['exit_code']}"
            raise ValueError(f"{name} failed: {reason}")
        return (work / (name + ".stdout")).read_text() if output is None else None

    source = args.manifest_path.resolve(strict=True) if args.manifest_path else args.source.absolute()
    frontend = str(args.frontend.resolve(strict=True))
    cmd = [frontend, "check", *(["--manifest-path"] if args.manifest_path else []), source.name]
    libraries = [os.path.relpath(lib.absolute(), source.parent) for lib in args.lib]
    for library in libraries:
        cmd.extend(["--lib", library])
    proof_input = work / "proof-input.json"
    phase("preview", [*cmd, "--llvm-proof-input", "--target-triple", args.target_triple,
                      "--data-layout", args.data_layout], proof_input, run_from=source.parent)
    with proof_input.open(encoding="utf-8") as stream:
        publication = json.load(stream, object_pairs_hook=fast.unique_fields)
    revision, llvm = publication["revision"], publication["llvm"]
    require(revision["input"]["version"] == 10, "expected wire 10")
    sources = read_sources(revision["input"], source, None if args.manifest_path else [source.name, *libraries])
    report["physical_inputs"] = len(sources.files)
    check_program = getattr(args, "require_source_program", False)
    # With exact declarations or realizations, the package walk scans every
    # text with the program's request, so the capture traces the whole walk.
    request = check_program and source_program.has_request(revision["input"])
    package_paths = [os.fsencode(owner) for owner, _, _, _ in sources.graph.packages] if args.manifest_path else []
    manifest_paths = set(package_paths)
    source_texts = {}
    if check_program:
        for path, _, text in sources.files:
            if path in manifest_paths:
                continue
            source_texts.setdefault(text, len(source_texts))
        source_program.check_source_texts((text for path, _, text in sources.files if path not in manifest_paths),
                                          bool(args.manifest_path), request)
    kinds = {"boxed-control-flow": "flow", "boxed-exact-program": "program", "finite-program": "finite",
             "storage-program": "storage", "storage-gemm-program": "storage", "entry-status": "entry",
             "assembled-bool": "dispatch", "boxed-exact-library": "library", "static-call": "forward",
             "unary-lookup": "lookup", "binary-lookup": "binary"}
    require(llvm["kind"] in kinds and llvm["triple"] == args.target_triple and llvm["layout"] == args.data_layout
            and llvm["verification_endpoint"] == "modeled-llvm-bytes" and llvm["verifier"] == "compiled-lean-checker"
            and llvm["official_kernel_checked"] is False and llvm["native_generated"] is False,
            "expected the compiled checker's LLVM publication for this target")
    graph = kinds[llvm["kind"]]
    if graph == "finite":
        report.update(endpoint="finite execution model and complete LLVM bytes", runtime_abi="hosted i32 exit status")
    if graph in ("entry", "dispatch"):
        report.update(endpoint="exit-status entry model and complete LLVM bytes", runtime_abi="hosted i32 exit status")
    if graph in TABLE_PRINTERS:
        report.update(endpoint=f"{'binary' if graph == 'binary' else 'unary'} table lookup model and complete LLVM bytes",
                      runtime_abi="i32 carrier tags with the 0xFFFFFFFF sentinel")
    data = llvm["ir"].encode("utf-8")
    (work / "preview.ll").write_bytes(data)
    if graph == "storage":
        report.update(endpoint="checked storage call schedule and complete LLVM bytes",
                      runtime_abi="hosted storage runtime calls and i32 exit status")
    namespace = {"flow": "FlowCertificate", "finite": "FiniteCertificate", "storage": "StorageCertificate",
                 "entry": "EntryCertificate", "dispatch": "DispatchCertificate", "library": "LibraryCertificate",
                 "forward": "ForwardCertificate", "lookup": "LookupCertificate",
                 "binary": "BinaryCertificate"}.get(graph, "BoxedCertificate")
    # The versioned Fast coverage ledger must cover this publication kind with
    # this certificate (#282); both modes record the ledger they used.
    ledger, ledger_sha256 = fast.coverage()
    require(ledger["publications"].get(llvm["kind"]) == f"VastitasOracle.{namespace}",
            f"the program is outside the certified fragment: the Fast coverage ledger version "
            f"{ledger['version']} does not cover the LLVM publication {llvm['kind']}")
    report["fast_coverage"] = {"version": ledger["version"], "sha256": ledger_sha256}
    traces, scan_traces, trace_arguments, trace_names = source_traces(
        work, sources.files, manifest_paths if check_program else set(), check_program, request)
    request_trace = work / "requests.jsonl" if request else None
    model = json.loads(phase("capture", [*lean, "--run", CAPTURE, "capture", proof_input, args.target_triple,
                                         args.data_layout, graph,
                                         *(["requests", "requests.jsonl"] if request else []),
                                         *trace_arguments[0]]),
                       object_pairs_hook=fast.unique_fields)
    require(model["kind"] == graph and model["ir"].encode("utf-8") == data, "captured model and public LLVM bytes differ")
    for name, arguments in zip(trace_names, trace_arguments[1:]):
        phase(name, [*lean, "--run", CAPTURE, "trace", *arguments])
    report["manifest_traces"] = len(traces)
    digest = hashlib.sha256()
    for piece in json.JSONEncoder(ensure_ascii=False, sort_keys=True, separators=(",", ":")).iterencode(revision):
        digest.update(piece.encode("utf-8"))
    report.update(bytes=len(data), llvm_sha256=official.digest(data), revision_sha256=digest.hexdigest(),
                  functions=len(model["functions"]),
                  # A library has no integer result.
                  integer_result=None if graph in NO_MAIN and model["value"] is None
                  else integer(model["value"]))
    def elaborate(name, module, text):
        (work / (module + ".lean")).write_text(text)
        phase(name, [*lean, "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"])

    batches = Batches(getattr(args, "modules_per_worker", 1), elaborate)
    authority = authority_modules(revision, model, args.target_triple, args.data_layout, data, sources, source_texts)
    for module, source_text in chain(declaration_modules(revision["input"]), authority):
        batches.push(module, source_text)
    module = "Authority"
    proof = PROOF
    goal = GOAL
    required_roots = [root.replace("BoxedCertificate", namespace) for root in ROOTS]
    if graph not in ("finite", "entry", "dispatch", *NO_MAIN):
        # The printed lines are checked in their own declarations (#1061).
        required_roots.append("VastitasProof.linesChecked")
    if namespace == "BoxedCertificate":
        required_roots.extend(["VastitasProof.typed", "VastitasProof.evaluated"])
    if graph == "flow":
        for name, helper, text in flow_helper_modules(model):
            batches.push(helper, text, name)
        module = "FlowEvaluation"
        proof = FLOW_PROOF
        required_roots.extend(["VastitasProof.typed", "VastitasProof.evaluated"])
    if graph == "finite":
        for name, helper, text in finite_helper_modules(model):
            batches.push(helper, text, name)
        module = "FinitePrinting"
        proof = FINITE_PROOF
        # The finite printer needs no line lemma.
        required_roots.remove("VastitasOracle.FiniteCertificate.printedLines")
        required_roots.extend(["VastitasProof.typed", "VastitasProof.evaluated", "VastitasProof.printed"])
    if graph == "storage":
        for name, helper, text in storage_helper_modules():
            batches.push(helper, text, name)
        module = "StorageGraph"
        proof = STORAGE_PROOF
        required_roots.extend(["VastitasProof.graphChecked", "VastitasProof.statusChecked"])
    if graph in ("entry", "dispatch"):
        for name, helper, text in entry_helper_modules(model):
            batches.push(helper, text, name)
        module = helper
        proof = ENTRY_PROOF
        # The entry and dispatch printers need no line lemma.
        required_roots.remove(f"VastitasOracle.{namespace}.printedLines")
        required_roots.extend(["VastitasProof.evaluated", "VastitasProof.printed"])
    if graph in NO_MAIN:
        for name, helper, text in library_helper_modules(model):
            batches.push(helper, text, name)
        module = helper
        proof = LIBRARY_PROOF if graph == "library" else TABLE_PROOF
        # The boxed library checks its lines with its own line lemma; the
        # table printers need none.
        if graph != "library":
            required_roots.remove(f"VastitasOracle.{namespace}.printedLines")
        required_roots.append("VastitasProof.linesChecked" if graph == "library" else "VastitasProof.printed")
    if check_program:
        for name, body in source_program.program_modules(sources.files, module, traces, scan_traces,
                                                            request_trace, package_paths, source_texts):
            batches.push(name, body)
        module = "SourceProgram"
        goal = "VastitasProof.sourceObligation"
        required_roots.extend(["And.intro", "VastitasProof.publicSource", goal])
        proof = "⟨publicSource, " + proof + "⟩"
    batches.finish(module)
    if args.candidate is None:
        (work / "Certificate.lean").write_text(certificate(proof, module, goal.rsplit(".", 1)[1]))
        axioms = phase("proof", [*lean, "-DwarningAsError=true", "-o", "Certificate.olean", "Certificate.lean"])
        official_axioms = re.fullmatch(r"'VastitasProof.checked' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*", axioms)
        require(official_axioms and set(filter(None, (official_axioms.group(1) or "").split(", "))) <= official.ALLOWED,
                "unexpected proof axioms")
    report["standard_environment"] = fast.standard(prefix, work)
    baseline = work / "authority.ndjson"
    closure, roots = fast.export_roots(work, env, prefix, baseline, module, required_roots, goal, "def",
                                       "boxed", args.timeout, reduction.measure)
    report["authority_closure"] = closure
    supplied = args.candidate
    if supplied is None:
        supplied = work / "generated.ndjson"
        phase("export_proof", [prefix / "bin/leanexport", "Certificate", "--", *roots, THEOREM], supplied)
    sealed = work / "sealed.ndjson"
    report["certificate"] = snapshot(supplied, baseline, sealed)
    report["private_file_bytes_at_seal"] = private_file_bytes(work)
    # Later stages read only the private, sealed file. Free the worker's copies
    # before the external checker needs memory and swap.
    baseline.unlink()
    if args.candidate is None:
        supplied.unlink()
    stats = fast.inspect_closure(sealed, THEOREM, proof_suffix=(closure["records"], tuple(goal.split("."))))
    report["exported_declarations"] = stats["declarations"]
    if args.mode == "official":
        # --from-export replays the constMap in an empty official kernel
        # environment and checks the reconstructed quotient primitives.
        out = phase("official_export", [prefix / "bin/leanchecker", "--from-export", sealed],
                    timeout=getattr(args, "official_timeout", OFFICIAL_TIMEOUT))
        require(out == "Lean default kernel accepts the solution\n" and not (work / "official_export.stderr").read_bytes(),
                "missing official replay of the complete export")
        report["official_replay"] = True
    else:
        policy = work / "nanoda.json"
        policy.write_text(json.dumps(fast.policy_for(sealed)))
        if sys.platform == "darwin":
            # Match the public Fast replay worker (#1069).
            env["MallocLargeCache"] = "0"
        out = phase("nanoda", ["/bin/sh", "-c", 'ulimit -S -s 49152 || exit 2; exec "$@"', "nanoda-stack",
                               prefix / "bin/nanoda_bin", policy])
        count = reduction.checked_count(out, (work / "nanoda.stderr").read_text(), stats["declarations"])
        require(count is not None, "nanoda did not confirm the complete declaration count")
        report["checked_declarations"] = count
    report["public_source_program_checked"] = check_program
    if args.save_candidate:
        with tempfile.TemporaryDirectory(dir=args.save_candidate.parent) as staging:
            complete = Path(staging) / "certificate.ndjson"
            shutil.copyfile(sealed, complete)
            os.link(complete, args.save_candidate)
    return roots


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sources = p.add_mutually_exclusive_group(required=True)
    sources.add_argument("--manifest-path", type=Path)
    sources.add_argument("--source", type=Path)
    p.add_argument("--lib", action="append", type=Path, default=[], help="flat source library, in load order")
    p.add_argument("--frontend", type=Path, default=ROOT / "target/debug/vastitas")
    p.add_argument("--target-triple", required=True)
    p.add_argument("--data-layout", required=True)
    p.add_argument("--mode", choices=["official", "fast"], required=True)
    p.add_argument("--candidate", type=Path)
    p.add_argument("--require-source-program", action="store_true",
                   help="also prove that the public wire program decoder accepts the physical source files and package manifests")
    p.add_argument("--save-candidate", type=Path)
    p.add_argument("--timeout", type=int, default=120, help="wall seconds per worker")
    p.add_argument("--official-timeout", type=int, default=OFFICIAL_TIMEOUT,
                   help="wall seconds of the Official replay")
    p.add_argument("--modules-per-worker", type=int, default=1,
                   help=f"elaborate consecutive generated modules together, as the public driver does with {MODULES_PER_WORKER}")
    add_memory_argument(p)
    args = p.parse_args()
    if args.manifest_path and args.lib:
        p.error("--lib requires a flat source")
    if args.timeout <= 0 or args.official_timeout <= 0:
        p.error("positive timeout required")
    if args.modules_per_worker <= 0:
        p.error("positive --modules-per-worker required")
    report = {"mode": args.mode, "endpoint": "boxed execution model and complete LLVM bytes",
              "verifier": "Lean 4.35.0 leanchecker" if args.mode == "official" else "nanoda 0.4.19",
              "target_triple": args.target_triple, "data_layout": args.data_layout,
              "runtime_abi": "boxed integer shim v1", "native_generated": False,
              "official_replay": False, "phases": []}
    try:
        with tempfile.TemporaryDirectory(prefix="vastitas-boxed-proof-") as tmp:
            verify(args, Path(tmp), report)
        report["status"] = "passed"
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        report.update(status="rejected", reason=str(exc))
    print(json.dumps(report, indent=2))
    return report["status"] != "passed"


if __name__ == "__main__":
    sys.exit(main())
