#!/usr/bin/env python3
"""Compare the exported functions of public libraries with their Lean model, a
separate Lean program and native code from the pinned host backend."""
import argparse
import itertools
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from run import HERE, ROOT, LEAN_COMMIT, LLVM_VERSION, capture, digest, emitter_comparison, ir_target

MISSING = 0xFFFFFFFF
UNARY = [(i,) for i in (0, 1, 2, 3, 4095, MISSING)]
AXIS = [0, 1, 2, 3, 4, 5, 6, 7, MISSING]
PERMUTATIONS = list(itertools.permutations(range(3)))


def composition(g, f):
    return PERMUTATIONS.index(tuple(PERMUTATIONS[g][i] for i in PERMUTATIONS[f]))


def s3_client():
    names = ["S3::p" + "".join(map(str, p)) for p in PERMUTATIONS]
    rows = [f"composeArrow({names[g]}, {names[f]}) == {names[composition(g, f)]}"
            for g, f in itertools.product(range(6), repeat=2)]
    return "use lib::S3;\nuse lib::composeArrow;\nfn main() -> Int { if " + " &&\n".join(rows) + " { 0 } else { 1 } }\n"


# name: (source, Lean reference, client, corpus file, {function: {arguments: ordinal}}, inputs)
CASES = {
    "table_fixture": (HERE / "TableComparison.vast", HERE / "TableComparison.lean",
                      lambda: (HERE / "TableMain.vast").read_text(), "unary-table.ll",
                      {"pick": {(0,): 1, (1,): 0, (2,): 1}}, UNARY),
    "closure_unit": (ROOT / "llvm/fixtures/ClosureUnit.vast", HERE / "ClosureUnitComparison.lean",
                     lambda: (HERE / "ClosureUnitMain.vast").read_text(), "closure-unit.ll",
                     {"unitAt": {(0,): 1, (1,): 2}}, UNARY),
    "call_fixture": (HERE / "CallComparison.vast", HERE / "CallComparison.lean",
                     lambda: (HERE / "TableMain.vast").read_text().replace("pick", "forward"), "static-call.ll",
                     {name: {(0,): 1, (1,): 0, (2,): 1} for name in ("pick", "forward")}, UNARY),
    "s3_composition": (ROOT / "llvm/fixtures/S3Composition.vast", HERE / "S3Comparison.lean", s3_client,
                       "s3-composition.ll",
                       {"composeArrow": {(g, f): composition(g, f) for g, f in itertools.product(range(6), repeat=2)}},
                       list(itertools.product(AXIS, repeat=2))),
}
BOUNDARIES = [(0,), (4096,), (3, 0), (2, 3), (16, 16), (32, 128), (2, 3, 4), (2, 2, 2, 2, 2, 2)]


def compare_emitter(lean, llvm, work, reference):
    """Record the call and switch rules of the pinned Lean emitter, and its bitcode if it has a backend."""
    result = emitter_comparison(lean)
    lines = (lean / result["source"]).read_text().splitlines()
    for name, needle in [("static_application", "def emitFullApp"), ("static_call", "buildCall2")]:
        result["observations"][name] = {"needle": needle, "matched_lines": [
            i for i, text in enumerate(lines, 1) if needle in text and
            (name == "static_application" or "(← getFunIdTy f) fv ys" in text)]}
        if not result["observations"][name]["matched_lines"]:
            raise ValueError(f"missing pinned emitter comparison point {name}")
    if "LLVM" not in json.loads(capture([lean / "bin/lean", "--features"])):
        result["execution_gap"] = "pinned Lean binary reports no LLVM feature"
        return result
    bc, ll = work / "reference.bc", work / "reference.ll"
    emission = subprocess.run([lean / "bin/lean", "-b", bc, reference], capture_output=True)
    if emission.returncode != 0 or not bc.is_file():
        result["execution_gap"] = "reference bitcode emission failed"
        return result
    dis = subprocess.run([llvm / "bin/llvm-dis", bc, "-o", ll], capture_output=True)
    if dis.returncode != 0 or not ll.is_file():
        result["execution_gap"] = "reference bitcode disassembly failed"
        return result
    text = ll.read_text().splitlines()
    result.update(executed=True, disassembled_sha256=digest(ll),
                  call_instructions=sum(" call " in line for line in text),
                  switch_lines=sum("switch " in line for line in text))
    return result


def check_changed_handoff(backend, original, changed, rejected):
    attempt = subprocess.run([backend, "emit", original, changed, rejected], capture_output=True, text=True)
    if (attempt.returncode == 0 or rejected.exists() or
            "complete LLVM byte comparison failed" not in attempt.stderr):
        raise ValueError(f"{changed.name}: expected byte mismatch before object emission")


def exports(module):
    """The symbol of each public function, from the comment line before its constants and its definition."""
    return dict(re.findall(r"^; public (.*)\n(?:@c\d.*\n)*define \w+ @(vq_f\d+)\(", module.read_text(encoding="utf-8"), re.M))


def lines(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def native(work, backend, module, queries):
    """Call each symbol of `queries` in one executable on its rows of words."""
    readback, obj, probe, exe = (work / name for name in ("readback.ll", "library.o", "probe.c", "probe"))
    shutil.copyfile(module, readback)
    capture([backend, "emit", module, readback, obj])
    source = ["#include <inttypes.h>", "#include <stdio.h>"]
    calls = []
    for symbol, rows in queries.items():
        arity = len(rows[0])
        source.append(f"extern uint32_t {symbol}({', '.join(['uint32_t'] * arity)});")
        scan = " ".join(['"%" SCNu32'] * arity)
        words = ", ".join(f"w[{i}]" for i in range(arity))
        calls.append(f"  for (int i = 0; i < {len(rows)}; ++i) {{\n"
                     f"    if (scanf({scan}, {', '.join(f'&w[{i}]' for i in range(arity))}) != {arity}) return 1;\n"
                     f'    printf("%" PRIu32 "\\n", {symbol}({words}));\n  }}')
    probe.write_text("\n".join([*source, "int main(void) {", "  uint32_t w[8];", *calls, "  return 0;", "}", ""]))
    capture(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", probe, obj, "-o", exe])
    output = subprocess.run([exe], input="".join(map(lines, queries.values())), text=True,
                            capture_output=True, check=True).stdout.split()
    results = iter(map(int, output))
    return {symbol: [next(results) for _ in rows] for symbol, rows in queries.items()}, obj.stat().st_size


def mutations(text):
    """Changes of each part of a table read, of its data and of the interface."""
    def replace(old, new):
        if old not in text:
            raise ValueError(f"missing marker {old!r}")
        return text.replace(old, new, 1)

    yield "trailing-bytes", text + b"\n"
    yield "bound", replace(b"icmp ult", b"icmp ule")
    yield "row-outside", replace(b"select i1", b"select i8")
    yield "element-size", replace(b"getelementptr i32,", b"getelementptr i8,")
    yield "load", replace(b" = load i32,", b" = load volatile i32,")
    yield "missing-ordinal", replace(b"i32 4294967295]", b"i32 4294967294]")
    yield "array-length", re.sub(rb"constant \[(\d+) x", lambda m: b"constant [%d x" % (int(m[1]) + 1), text, count=1)
    yield "sizes", re.sub(rb"; table (\d+)", lambda m: b"; table %d" % (int(m[1]) + 1), text, count=1)
    yield "result-abi", replace(b"define i32 @vq_f0", b"define i64 @vq_f0")
    yield "visibility", replace(b"define i32 @vq_f0", b"define internal i32 @vq_f0")
    if b" = mul i32" in text:
        yield "stride", re.sub(rb"( = mul i32 %\w+, )(\d+)", lambda m: m[1] + b"%d" % (int(m[2]) - 1), text, count=1)
        yield "both-bounds", replace(b" = and i1", b" = or i1")
    if b" = call i32 @vq_f0(i32 %b0v0)" in text:
        yield "constant-argument", replace(b"@vq_f0(i32 %b0v0)\n  ret", b"@vq_f0(i32 0)\n  ret")
        yield "call-of-itself", replace(b" = call i32 @vq_f0", b" = call i32 @vq_f1")


class Host:
    def __init__(self, frontend, backend, lean, llvm):
        self.frontend, self.backend, self.lean, self.llvm = frontend, backend, lean, llvm
        self.target = dict(line.split("=", 1) for line in capture([backend, "describe"]).splitlines())
        if self.target["llvm"] != LLVM_VERSION or capture([llvm / "bin/llvm-config", "--version"]) != LLVM_VERSION:
            raise ValueError(f"expected LLVM {LLVM_VERSION}")
        if LEAN_COMMIT not in capture([lean / "bin/lean", "--version"]):
            raise ValueError("unexpected Lean commit")
        report = json.loads((HERE / "results/macos-arm64/unary-table.json").read_bytes())
        self.corpus = ir_target(self.target) == ir_target(report["target"])

    def probe(self, *args, rows=()):
        command = [self.lean / "bin/lake", "-d", ROOT / "lean-kernel", "env", "lean", "--run", HERE / "LibraryProbe.lean"]
        return subprocess.run([*command, *args], cwd=ROOT, input=lines(rows), text=True, check=True,
                              stdout=subprocess.PIPE).stdout

    def preview(self, manifest, *options):
        return subprocess.run([self.frontend, "check", "--manifest-path", manifest, "--llvm-preview",
                               "--target-triple", self.target["triple"], "--data-layout", self.target["layout"],
                               *options], cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout

    def compare(self, work, module, functions):
        """Native code, the model and the expected ordinals agree at every row of each function."""
        symbols = exports(module)
        if set(symbols) != set(functions):
            raise ValueError(f"{module.name}: other public functions {sorted(symbols)}")
        results, size = native(work, self.backend, module, {symbols[n]: rows for n, (rows, _) in functions.items()})
        for name, (rows, expected) in functions.items():
            model = list(map(int, self.probe("evaluate", module, name, rows=rows).split()))
            if not model == results[symbols[name]] == [expected(row) for row in rows]:
                raise ValueError(f"{module.name}: the model, the object and the expected ordinals of {name} differ")
        return {"exports": symbols, "module_bytes": module.stat().st_size, "module_sha256": digest(module),
                "object_bytes": size, "matched_inputs": {n: len(rows) for n, (rows, _) in functions.items()}}

    def reject(self, work, module):
        original, changed = module.read_bytes(), []
        for name, data in mutations(original):
            if data == original:
                raise ValueError(f"ineffective change {name}")
            changed.append(work / f"{name}.ll")
            changed[-1].write_bytes(data)
            check_changed_handoff(self.backend, module, changed[-1], work / f"{name}.o")
        self.probe("reject", *changed)
        return [path.stem for path in changed]

    def package(self, folder, name, source, dependency=None):
        folder.mkdir()
        (folder / "main.vast").write_text(source)
        manifest = folder / "Vastitas.toml"
        manifest.write_text(f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2026"\nroot = "main.vast"\n' +
                            (f'[dependencies]\nlib = {{ path = "../{dependency}" }}\n' if dependency else ""))
        return manifest

    def case(self, work, name):
        source, reference, client, corpus, functions, inputs = CASES[name]
        manifest = self.package(work / "library", name, source.read_text())
        module = work / "library.ll"
        module.write_bytes(self.preview(manifest))
        receipt = work / "revision.json"
        receipt.write_text(capture([self.frontend, "check", "--manifest-path", manifest, "--print-function-revision"],
                                   cwd=work))
        if self.preview(manifest, "--expect-function-revision", receipt) != module.read_bytes():
            raise ValueError(f"{name}: replaying the checked revision gives other bytes")
        # The target header is part of the corpus theorem. Other hosts emit their own header.
        if self.corpus and module.read_bytes() != (ROOT / "llvm/src" / corpus).read_bytes():
            raise ValueError(f"{name}: the public preview differs from the retained corpus")
        # The default Lean/C build calls the same functions from an ordinary client package.
        app = self.package(work / "app", name + "_client", client(), "library")
        capture([self.frontend, "build", "--manifest-path", app, "-o", work / "client"], cwd=work)
        capture([work / "client"])
        report = self.compare(work, module, {
            function: (inputs, lambda row, table=table: table.get(row, MISSING)) for function, table in functions.items()})
        table = next(iter(functions.values()))
        if (list(map(int, capture([self.lean / "bin/lean", "--run", reference]).split()))
                != [table.get(row, MISSING) for row in inputs]):
            raise ValueError(f"{name}: the separate Lean program has other results")
        return {**report, "source_sha256": digest(source), "reference_sha256": digest(reference),
                "rejected_by_reader_and_handoff": self.reject(work, module)}

    def reversed_operands(self, work):
        """The composition with exchanged source operands is another library."""
        source, _, _, _, _, inputs = CASES["s3_composition"]
        text = source.read_text()
        if text.count(">(g, f)") != 1:
            raise ValueError("expected one composition")
        module = work / "library.ll"
        module.write_bytes(self.preview(self.package(work / "library", "s3_composition",
                                                     text.replace(">(g, f)", ">(f, g)"))))
        return self.compare(work, module, {"composeArrow": (
            inputs, lambda row: composition(row[1], row[0]) if max(row) < 6 else MISSING)})

    def boundary(self, work, dims):
        module = work / "table.ll"
        self.probe("table", self.target["triple"], self.target["layout"], " ".join(map(str, dims)), module)
        rows = list(itertools.product(*([*range(n + 1), 1 << 31, MISSING] for n in dims)))

        def expected(row):
            index = 0
            for word, size in zip(row, dims):
                if word >= size:
                    return MISSING
                index = index * size + word
            total = 1
            for size in dims:
                total *= size
            return total - 1 - index

        return {"dims": dims, **self.compare(work, module, {"read": (rows, expected)})}


def run(frontend, backend, lean, llvm):
    host = Host(frontend, backend, lean, llvm)
    report = {"status": "passed", "target": host.target, "cases": {}, "boundaries": []}
    with tempfile.TemporaryDirectory(prefix="vastitas-llvm-library-") as tmp:
        def folder(name):
            path = Path(tmp) / name
            path.mkdir()
            return path
        for name in CASES:
            report["cases"][name] = host.case(folder(name), name)
        report["reversed_operands"] = host.reversed_operands(folder("reversed"))
        for dims in BOUNDARIES:
            report["boundaries"].append(host.boundary(folder("x".join(map(str, dims))), dims))
        report["emitter_comparison"] = compare_emitter(lean, llvm, Path(tmp), HERE / "CallComparison.lean")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("--frontend", "--backend", "--lean-prefix", "--llvm-prefix"):
        parser.add_argument(flag, type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.frontend.resolve(), args.backend.resolve(),
                         args.lean_prefix.resolve(), args.llvm_prefix.resolve()), indent=2))
