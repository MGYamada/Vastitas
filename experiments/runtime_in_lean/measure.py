#!/usr/bin/env python3
"""Compare two ways to write the runtime in Lean: ordinary functions and LLVM IR.

The script builds both candidates and a plain C reference with one Clang and
the same flags. It checks every result, counts the runtime events of the
ordinary functions, times the candidates in rotating order, and writes one JSON
record. README.md explains the cases. `measure.py --table RECORD...` prints the
rows of its table.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "compiler_validation/performance"))
from harness import LEAN_COMMIT, LLVM_VERSION, capture, cpu_name, digest, host_key, linux_runtime_libraries
import verdict

SOURCES = ("Ordinary.lean", "Direct.lean", "arms.h", "reference.c", "counted.c", "driver.c", "measure.py")
INCLUDES = ("lean-kernel/native",)
RUNTIME = ("llvm/runtime/exact.c", "lean-kernel/native/storage.c")
ROUNDS, LEAST_NANOSECONDS = 24, 1_000_000
# A program that uses the view check of the ordinary form and no Lean library.
ALONE = """#include "arms.h"
int main(void) { return !(ordinary_view(64, 0, 2, 4, 2) == 0 && ordinary_view(63, 0, 2, 4, 2) == 4); }
"""
# These cases repeat a small operation, whose size says nothing.
PER_CALL = ("view", "nat-add-separate", "nat-add-small", "nat-add-large")
# The caller of the ordinary form gives away the last reference to its operands.
UNSAFE = "ordinary_unsafe_product"


def function_body(text, name):
    """The body of a function in generated C or LLVM IR."""
    match = re.search(rf"^[^\n;]*\b{re.escape(name)}\([^\n;]*\{{\n(.*?)^\}}", text, re.M | re.S)
    if match is None:
        raise ValueError(f"missing function {name}")
    return match[1]


def releases_before_call(source):
    """Whether the generated C releases an operand before OpenBLAS reads its elements."""
    body = function_body(source, UNSAFE)
    return "lean_dec" in body[:body.index("cblas_dgemm(")]


def calls(module, name):
    """The functions that a compiled function calls, without the intrinsics that emit no code."""
    found = re.findall(r"\bcall\b[^@\n]*@([\w.$]+)\(", function_body(module, name))
    return sorted({callee for callee in found if not callee.startswith(("llvm.lifetime", "llvm.assume", "llvm.experimental"))})


def addition_loop(assembly):
    """One indirect call site on either host, with no candidate-specific calls."""
    match = re.search(r"^_?add_many:.*?\n(.*?)(?:^\s*\.cfi_endproc|^\s*\.size\s+add_many,)",
                      assembly, re.M | re.S)
    if not match:
        raise ValueError("missing optimized addition loop")
    body = match[1]
    calls = re.findall(r"^\s*(?:blr\s+x\d+|callq?\s+\*[^\n]+)", body, re.M)
    if len(calls) != 1 or "nat_add" in body or "ordinary_borrowed" in body:
        raise ValueError("the addition loop must have one indirect call and no arm selection")
    return calls[0].strip()


def check_addition_orders(row):
    """Check positions and immediate predecessors within the timed batches."""
    arms = {"c", "direct", "ordinary", "control"}
    orders = row.get("orders", [])
    if (len(orders) != 8 or any(len(order) != 4 or set(order) != arms for order in orders)
            or any(a != b[::-1] for a, b in zip(orders[::2], orders[1::2]))
            or any(Counter(column) != {arm: 2 for arm in arms} for column in zip(*orders))):
        raise ValueError("unbalanced addition order")
    pairs = Counter(pair for order in orders for pair in zip(order, order[1:]))
    if pairs != {(a, b): 2 for a in arms for b in arms if a != b}:
        raise ValueError("unbalanced addition predecessors")
    if (row["calls"] <= 0 or row["n"] <= 0 or row["calls"] % (len(orders) * row["n"])
            or len(row["nanoseconds"]) != ROUNDS
            or any(sample.keys() != arms or min(sample.values()) <= 0 for sample in row["nanoseconds"])):
        raise ValueError("incomplete addition samples")


def addition_verdict(summary):
    """A control is centered at one only if its two-sided interval includes one."""
    lo, hi = summary["control"]["interval"]
    return {"control_includes_one": lo <= 1 <= hi,
            "direct_within_budget": summary["direct"]["interval"][1] <= 1.10}


def summarize(row, budgets):
    """The ratio of each candidate to C, and the time of one call."""
    samples, calls = row["nanoseconds"], row["calls"]
    result = {}
    for arm in samples[0]:
        if arm == "c":
            continue
        ratio, interval = verdict.median_interval([sample[arm] / sample["c"] for sample in samples], budgets)
        result[arm] = {"median_ratio": ratio, "interval": interval,
                       "judgement": verdict.judge(interval, budgets["bulk"]["ratio"])}
    for arm in samples[0]:
        result.setdefault(arm, {})["nanoseconds"] = statistics.median(sample[arm] for sample in samples) / calls
    return result


def table(records):
    """The rows of README.md: the C time of one call and the ratios on each host."""
    rows = []
    for index, row in enumerate(records[0]["times"]):
        cells = [f"`{row['case']}` {row['n']}" if row["case"] not in PER_CALL else f"`{row['case']}`"]
        for record in records:
            summary = record["times"][index]["summary"]
            ratios = (f"{summary[arm]['median_ratio']:.2f}" if arm in summary else "–"
                      for arm in ("direct", "ordinary", "blocks"))
            cells += [f"{summary['c']['nanoseconds']:.1f}", *ratios]
        rows.append("| " + " | ".join(cells) + " |")
    return "\n".join(rows)


def build(args, work, environment):
    lean, include = args.lean_prefix / "bin/lean", args.lean_prefix / "include"
    run = lambda *command, **options: subprocess.run(command, cwd=work, env=environment, check=True, **options)
    run(lean, f"--root={HERE}", "-DwarningAsError=true", "-c", work / "Ordinary.c", HERE / "Ordinary.lean")
    direct = capture([lean, "-DwarningAsError=true", "--run", HERE / "Direct.lean"])
    (work / "direct.ll").write_text(direct + "\n")
    accesses = capture([lean, "--run", HERE / "Direct.lean", "accesses"]).splitlines()
    sdk = ["-isysroot", environment["SDKROOT"]] if sys.platform == "darwin" else []
    includes = [f"-I{HERE}", f"-I{work}", "-isystem", include, "-isystem", args.openblas_prefix / "include",
                *(f"-I{ROOT / name}" for name in INCLUDES)]
    compile_ = lambda source, output, *flags: run(args.clang, *sdk, "-std=c11", *flags, *includes, "-c", source, "-o", work / output)
    strict = ["-O3", "-Wall", "-Wextra", "-Werror"]
    compile_(HERE / "reference.c", "reference.o", *strict)
    for name in RUNTIME:
        compile_(ROOT / name, Path(name).stem + ".o", *strict)
    compile_(HERE / "driver.c", "driver.o", *strict)
    run(args.clang, *sdk, "-std=c11", *strict, *includes, "-S", HERE / "driver.c", "-o", work / "driver.s")
    indirect = addition_loop((work / "driver.s").read_text())
    compile_(work / "Ordinary.c", "ordinary.o", "-O3")
    compile_(HERE / "driver.c", "driver-counted.o", *strict, "-DCOUNTED")
    compile_(HERE / "counted.c", "counted.o", "-O0", "-finstrument-functions")
    run(args.clang, *sdk, "-O3", "-Wno-override-module", "-c", work / "direct.ll", "-o", work / "direct.o")
    run(args.clang, *sdk, "-std=c11", "-O3", *includes, "-S", "-emit-llvm", work / "Ordinary.c", "-o", work / "ordinary.ll")
    libraries = [args.openblas_prefix / "lib/libopenblas.a"]
    if sys.platform.startswith("linux"):
        libraries += [f"-L{linux_runtime_libraries(args.lean_prefix, work)}", "-lm", "-lpthread"]
    shared = [work / name for name in ("reference.o", "exact.o", "storage.o", "direct.o")]
    for driver, ordinary, output in (("driver.o", "ordinary.o", "driver"),
                                     ("driver-counted.o", "counted.o", "driver-counted")):
        run(args.lean_prefix / "bin/leanc", *sdk, work / driver, work / ordinary, *shared, *libraries, "-o", work / output)
    # A program with storage links no Lean runtime. Only the functions that it uses must resolve.
    (work / "alone.c").write_text(ALONE)
    compile_(work / "alone.c", "alone.o", *strict, f"-I{HERE}")
    compile_(work / "Ordinary.c", "sections.o", "-O3", "-ffunction-sections", "-fdata-sections")
    drop = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"
    run("cc", work / "alone.o", work / "sections.o", drop, "-o", work / "alone")
    run(work / "alone")
    names = ("loads", "stores", "moves", "calls")
    direct_accesses = {}
    for line in accesses:
        name, *numbers, callees = line.split(" ")
        direct_accesses[name] = dict(zip(names, [*map(int, numbers), callees.split(",") if callees else []]))
    module = (work / "ordinary.ll").read_text()
    exported = re.findall(r"@\[export (ordinary_\w+)\]", (HERE / "Ordinary.lean").read_text())
    return {"addition_call": indirect, "direct_accesses": direct_accesses,
            "ordinary_calls": {name: calls(module, name) for name in exported},
            "unsafe_product_releases_before_call": releases_before_call((work / "Ordinary.c").read_text())}


def main():
    if sys.argv[1:2] == ["--table"]:
        print(table([json.loads(Path(path).read_text()) for path in sys.argv[2:]]))
        return
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for flag in ("clang", "lean-prefix", "openblas-prefix"):
        parser.add_argument("--" + flag, required=True, type=lambda path: Path(path).resolve(strict=True))
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--smoke", action="store_true", help="time each case once and judge nothing; any Clang")
    args = parser.parse_args()
    budgets = verdict.load()
    clang = capture([args.clang, "--version"]).splitlines()[0]
    if not args.smoke and f"clang version {LLVM_VERSION} " not in clang + " ":
        raise SystemExit(f"timing needs Clang {LLVM_VERSION}, the version of the LLVM object generation")
    if LEAN_COMMIT not in capture([args.lean_prefix / "bin/lean", "--version"]):
        raise SystemExit("the Lean toolchain differs from the pin")
    environment = dict(os.environ, OPENBLAS_NUM_THREADS="1")
    if sys.platform == "darwin":
        environment["SDKROOT"] = capture(["xcrun", "--show-sdk-path"])
    else:
        environment["LEAN_CC"] = "cc"
    rounds, least = (1, 1) if args.smoke else (ROUNDS, LEAST_NANOSECONDS)
    with tempfile.TemporaryDirectory(prefix="vastitas-runtime-") as directory:
        work = Path(directory)
        inspection = build(args, work, environment)
        lines = lambda *command: [json.loads(line) for line in
                                  capture([str(part) for part in command], env=environment).splitlines()]
        events = lines(work / "driver-counted", "count")
        times = lines(work / "driver", "time", rounds, least)
    for row in times:
        del row["sink"]
        if not args.smoke:
            if row["case"].startswith("nat-add-"):
                check_addition_orders(row)
            row["summary"] = summarize(row, budgets)
            if row["case"] == "nat-add-small":
                row["acceptance"] = addition_verdict(row["summary"])
    record = {
        "schema": 2, "smoke": args.smoke, "clang": clang,
        "host": {"key": host_key(), "system": platform.system(), "machine": platform.machine(), "cpu": cpu_name()},
        "sources": {name: digest(HERE / name) for name in SOURCES} | {name: digest(ROOT / name) for name in RUNTIME},
        **inspection, "events": events, "times": times}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
    for row in times:
        summary = row.get("summary", {})
        print(f"{row['case']} {row['n']}: " + (", ".join(
            f"{arm} {value['median_ratio']:.2f} [{value['interval'][0]:.2f}, {value['interval'][1]:.2f}]"
            for arm, value in summary.items() if "median_ratio" in value)
            + f"; C {summary['c']['nanoseconds']:.1f} ns" if summary else "every candidate gave the expected result"))


if __name__ == "__main__":
    main()
