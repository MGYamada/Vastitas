#!/usr/bin/env python3
"""Measure one checked boxed Nat/Int library against equivalent C."""

import argparse
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import sys
import tempfile

from measure_s3 import cpu_name
from run import HERE, ROOT, LEAN_COMMIT, LLVM_VERSION, capture, digest, linux_runtime_libraries
from run_library import exports


def sample(programs, count, scope):
    repeats = (1 << 18) // count
    samples = []
    heap_results = None
    for index in range(13):
        order = list(programs) if index % 2 else list(reversed(programs))
        times = {}
        for name in order:
            elapsed, observed_heaps = map(int, capture([
                programs[name], str(count), str(repeats), scope,
            ]).split())
            if elapsed <= 0 or (heap_results is not None and observed_heaps != heap_results):
                raise ValueError("invalid timing sample or different result representation")
            heap_results = observed_heaps
            times[name] = elapsed
        if index:
            samples.append({"order": order, "elapsed_ns": times})
    ratios = [pair["elapsed_ns"]["llvm"] / pair["elapsed_ns"]["plain_c"] for pair in samples]
    rng = random.Random(753)
    bootstrap = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(5000))
    return {
        "scope": scope,
        "inputs": count,
        "passes": repeats,
        "calls": count * repeats,
        "heap_results": heap_results,
        "raw_pairs": samples,
        "paired_median_ratio": statistics.median(ratios),
        "within_run_bootstrap_95": [bootstrap[124], bootstrap[4874]],
    }


def measure(work, args):
    target = dict(line.split("=", 1) for line in capture([args.backend, "describe"]).splitlines())
    if target["llvm"] != LLVM_VERSION:
        raise ValueError(f"expected LLVM {LLVM_VERSION}")
    lean = args.lean_prefix
    if LEAN_COMMIT not in capture([lean / "bin/lean", "--version"]):
        raise ValueError("Lean toolchain commit differs from the pin")
    phases = {}

    def phase(name, command, env=None):
        log = work / "phase.json"
        output = subprocess.check_output(
            [sys.executable, HERE / "measure.py", log, "--", *command], cwd=work, env=env,
        )
        phases[name] = json.loads(log.read_bytes())
        return output

    fixture = ROOT / "llvm/fixtures/BoxedArithmetic.vast"
    corpus = ROOT / "llvm/src/boxed-arithmetic.ll"
    runtime = ROOT / "llvm/runtime/exact.c"
    manifest = work / "Vastitas.toml"
    manifest.write_text('[package]\nname = "boxed_arithmetic"\nversion = "0.1.0"\n'
                        'edition = "2026"\nroot = "main.vast"\n')
    shutil.copyfile(fixture, work / "main.vast")
    capture_target = ["--target-triple", target["triple"], "--data-layout", target["layout"]]
    publication = json.loads(phase("public_check_and_emission", [
        args.frontend, "check", "--manifest-path", manifest, "--llvm-proof-input", *capture_target,
    ]))
    llvm = publication["llvm"]
    if (llvm["kind"], llvm["triple"], llvm["layout"]) != (
            "library", target["triple"], target["layout"]):
        raise ValueError("unexpected checked LLVM target or library profile")
    checked = work / "checked.ll"
    checked.write_bytes(llvm["ir"].encode("ascii"))
    if checked.read_bytes().split(b"\n", 2)[2] != corpus.read_bytes().split(b"\n", 2)[2]:
        raise ValueError("checked function body differs from the matched C workload")
    handoff = work / "handoff.ll"
    shutil.copyfile(checked, handoff)
    phase("llvm_object", [args.backend, "emit", checked, handoff, "llvm.o"])

    flags = ["-target", target["triple"], "-std=c11", "-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror"]
    sdk = ["-isysroot", capture(["xcrun", "--show-sdk-path"])] if sys.platform == "darwin" else []
    control = HERE / "ExactArithmetic.c"
    probe = HERE / "ExactArithmeticProbe.c"
    # Both arms define and call the symbol of the public module under the name in the C sources.
    flags.append("-Dvq_exact=" + exports(checked)["quotient"])
    for name, source in [("runtime", runtime), ("plain_c", control), ("probe", probe)]:
        phase("compile_" + name, [
            args.clang, *sdk, *flags, "-isystem", lean / "include", "-c", source, "-o", name + ".o",
        ])

    programs = {name: work / (name + "-probe") for name in ("llvm", "plain_c")}
    link_env = None
    libraries = []
    if sys.platform.startswith("linux"):
        link_env = dict(os.environ, LEAN_CC="cc")
        libraries = ["-L" + str(linux_runtime_libraries(lean, work)), "-lm", "-lpthread"]
    for name, program in programs.items():
        phase("link_" + name, [
            lean / "bin/leanc", *sdk, "probe.o", "runtime.o", name + ".o", *libraries, "-o", program,
        ], env=link_env)
        phase("verify_" + name, [program])

    samples = [] if args.smoke else [
        sample(programs, count, scope)
        for count in (64, 4096, 65536)
        for scope in ("prepared", "full")
    ]
    sources = [fixture, corpus, runtime, control, probe, Path(__file__).resolve(),
               HERE / "measure.py", HERE / "measure_s3.py", HERE / "run.py"]
    artifacts = [checked, manifest, work / "llvm.o", work / "plain_c.o", *programs.values()]
    return {
        "status": "passed",
        "target": target,
        "host": {"system": platform.system(), "release": platform.release(), "cpu": cpu_name()},
        "threads": 1,
        "c_compiler": capture([args.clang, "--version"]).splitlines()[0],
        "c_flags": flags,
        "phases": phases,
        "sources": {str(path.relative_to(ROOT)): digest(path) for path in sources},
        "tools": {
            "frontend": digest(args.frontend),
            "llvm_adapter": digest(args.backend),
            "clang": digest(args.clang),
            "lean": digest(lean / "bin/lean"),
        },
        "artifacts": {path.name: {"bytes": path.stat().st_size, "sha256": digest(path)} for path in artifacts},
        "samples": samples,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("frontend", "backend", "clang", "lean-prefix"):
        parser.add_argument("--" + flag, required=True, type=lambda path: Path(path).resolve(strict=True))
    parser.add_argument("--smoke", action="store_true", help="check full integer results without timing batches")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vastitas-exact-timing-") as directory:
        print(json.dumps(measure(Path(directory), args), indent=2))


if __name__ == "__main__":
    main()
