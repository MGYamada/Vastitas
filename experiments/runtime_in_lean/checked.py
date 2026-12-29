#!/usr/bin/env python3
"""Compare the checked runtime object with the retained C controls (#1208).

The production backend checks the target, compares the complete module and
runs the runtime pipeline. Only the C controls have their symbols renamed.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import measure
from measure import ROOT, HERE, LLVM_VERSION, LEAN_COMMIT, capture, digest, host_key, linux_runtime_libraries
import verdict

BACKEND = ROOT / "target/lake/release/vastitas-llvm"
PRIMITIVES = ROOT / "target/lake/native/libvastitas_llvm_primitive.a"
NATIVE = ROOT / "lean-kernel/native"
OLD = ROOT / "llvm/runtime"
CONTROL = (HERE / "exchange.c", NATIVE / "diagonal.c", OLD / "exact.c", OLD / "extent.c",
           OLD / "output.c", OLD / "primitive.c")
PARTS = ["exact", "extent", "output", "primitive", "storage"]


def build(work, clang, lean, env):
    target = dict(row.split("=", 1) for row in capture([BACKEND, "describe"]).splitlines())
    if target["llvm"] != LLVM_VERSION:
        raise ValueError("the backend differs from the SDK pin")

    def run(*args):
        subprocess.run(args, cwd=ROOT, env=env, check=True)

    ir, runtime = work / "runtime.ll", work / "runtime.o"
    run("lake", "build", "+cli.Runtime.Header")
    run("lake", "env", "lean", "--run", "scripts/emit_runtime.lean", target["triple"], target["layout"], ir, *PARTS)
    run(BACKEND, "emit-runtime", ir, ir, runtime)
    symbols = re.findall(r"^define (?!internal )[^@\n]*@(\w+)\(", ir.read_text(), re.M)
    if not symbols or len(set(symbols)) != len(symbols):
        raise ValueError("missing or repeated entry point")
    rename = work / "reference.h"
    rename.write_text("".join(f"#define {name} reference_{name}\n" for name in symbols))
    sdk = ["-isysroot", env["SDKROOT"]] if sys.platform == "darwin" else []
    flags = [*sdk, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffp-contract=off",
             "-I", NATIVE, "-isystem", lean / "include"]
    objects = []
    for source in CONTROL:
        obj = work / (source.stem + ".o")
        run(clang, *flags, "-include", rename, "-c", source, "-o", obj)
        objects.append(obj)
    run(clang, *flags, "-c", HERE / "checked.c", "-o", work / "driver.o")
    libraries = []
    if sys.platform.startswith("linux"):
        libraries = [f"-L{linux_runtime_libraries(lean, work)}", "-lm", "-lpthread"]
    run(lean / "bin/leanc", *sdk, work / "driver.o", *objects, runtime, PRIMITIVES, *libraries, "-o", work / "compare")
    return dict(target=target, llvm_sha256=digest(ir), object_sha256=digest(runtime),
                primitive_archive_sha256=digest(PRIMITIVES))


def check_rows(lines, smoke):
    expected = str(2**100)
    if lines[:2] != [expected, expected]:
        raise ValueError("integer printing differs from 2^100")
    rows = [json.loads(line) for line in lines[2:]]
    identities = {(item["case"], item["scalar"], item["n"]) for item in rows}
    required = cases()
    if identities != required or len(rows) != len(required):
        raise ValueError("incomplete or duplicated runtime cases")
    budgets = verdict.load()
    for row in rows:
        samples = row["nanoseconds"]
        if len(samples) != (1 if smoke else measure.ROUNDS) or type(row["calls"]) is not int or row["calls"] < 1:
            raise ValueError("incomplete runtime pairs")
        if any(set(p) != {"c", "runtime"} or
               any(type(ns) is not int or ns < int(not smoke) for ns in p.values()) for p in samples):
            raise ValueError("invalid runtime sample")
        if not smoke:
            row["summary"] = measure.summarize(row, budgets)
    return rows


def cases_1208():
    small = ["allocate-drop", "store", "expect", "message"]
    bulk = ["fill", "copy", "pack3", "regroup3", "scale", "adjoint"]
    scalar = ["nat-add-small", "nat-add-big", "nat-sub", "int-mul", "int-div", "int-lt",
              "nat-to-int", "retain-release", "pair-project", "print", "primitive"]
    return ({(name, tag, 8) for name in small + bulk for tag in range(4)} |
            {(name, tag, 128) for name in bulk for tag in range(4)} |
            {(name, 0, 8) for name in scalar})


def cases():
    transfers = {(name, tag, 8) for tag in range(4) for name in ("cell-load", "cell-store", "cell-fill")}
    return cases_1208() | transfers | {("cell-fill", tag, 128) for tag in range(4)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", required=True, type=Path)
    parser.add_argument("--lean-prefix", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    version = capture([args.clang, "--version"]).splitlines()[0]
    if not args.smoke and f"clang version {LLVM_VERSION} " not in version + " ":
        raise ValueError(f"measurement requires Clang {LLVM_VERSION}")
    if LEAN_COMMIT not in capture([args.lean_prefix / "bin/lean", "--version"]):
        raise ValueError("Lean installation differs from the pinned version")
    env = dict(os.environ)
    if sys.platform == "darwin":
        env["SDKROOT"] = capture(["xcrun", "--show-sdk-path"])
    else:
        env["LEAN_CC"] = "cc"
    with tempfile.TemporaryDirectory(prefix="vastitas-checked-runtime-") as directory:
        work = Path(directory)
        inspection = build(work, args.clang.resolve(), args.lean_prefix.resolve(), env)
        result = subprocess.run([work / "compare", "1" if args.smoke else str(measure.ROUNDS)], env=env,
                                check=True, stdout=subprocess.PIPE, text=True, timeout=240)
    rows = check_rows(result.stdout.splitlines(), args.smoke)
    sources = [*CONTROL, NATIVE / "storage.c", NATIVE / "storage.h", NATIVE / "diagonal.h", NATIVE / "diagonal_kernels.inc",
               NATIVE / "runtime_abi.h", OLD / "streams.h",
               HERE / "checked.c", Path(__file__).resolve(), HERE / "measure.py",
               ROOT / "scripts/emit_runtime.lean", ROOT / "cli/Runtime.lean", *(ROOT / "cli/Runtime").glob("*.lean")]
    record = {"schema": 1, "smoke": args.smoke, "host": host_key(), "clang": version,
              "lean": LEAN_COMMIT, "pipeline": "default<O2>", **inspection,
              "sources": {str(path.relative_to(ROOT)): digest(path) for path in sources}, "times": rows}
    if not args.smoke:
        record["cpu"] = measure.cpu_name()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
    print(f"{len(rows)} generated-runtime comparisons passed on {record['host']}")
    if not args.smoke:
        for row in rows:
            results = row["summary"]
            ratio = results["runtime"]
            lo, hi = ratio["interval"]
            print(f"{row['case']} {row['scalar']} {row['n']}: {ratio['median_ratio']:.3f} "
                  f"[{lo:.3f}, {hi:.3f}] C {results['c']['nanoseconds']:.2f} ns")


if __name__ == "__main__":
    main()
