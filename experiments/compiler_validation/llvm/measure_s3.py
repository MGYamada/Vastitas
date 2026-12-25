#!/usr/bin/env python3
"""Measure the public S3 composition library and standalone C on the same ordinal pairs."""
import argparse
import itertools
import json
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import sys
import tempfile

from run import HERE, ROOT, LLVM_VERSION, capture, digest, ir_target
from run_library import exports


def sample_pair(programs, count, scope):
    # Every sample performs at least four million calls. A fresh process owns the inputs.
    repeats = (1 << 22) // count
    calls = count * repeats
    rows = []
    checksum = None
    for index in range(13):
        times = {}
        order = list(programs) if index % 2 else list(reversed(programs))
        for name in order:
            elapsed, value = map(int, capture([programs[name], str(count), str(repeats), scope]).split())
            if elapsed <= 0 or (checksum is not None and value != checksum):
                raise ValueError("invalid measurement or different batch result")
            checksum = value
            times[name] = elapsed
        if index:  # First pair warms both implementations and is excluded.
            rows.append({"order": order, "elapsed_ns": times})
    ratios = [r["elapsed_ns"]["llvm"] / r["elapsed_ns"]["plain_c"] for r in rows]
    rng = random.Random(753)
    bootstrap = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(5000))
    return {"scope": scope, "pairs": count, "input_bytes": count * 8, "passes": repeats,
            "calls": calls, "checksum": checksum, "raw_pairs": rows,
            "median_ns_per_call": {name: statistics.median(r["elapsed_ns"][name] for r in rows) / calls
                                   for name in programs},
            "paired_median_ratio": statistics.median(ratios),
            "within_run_bootstrap_95": [bootstrap[124], bootstrap[4874]]}


def cpu_name():
    if sys.platform == "darwin":
        return capture(["sysctl", "-n", "machdep.cpu.brand_string"])
    for line in Path("/proc/cpuinfo").read_text().splitlines():
        if line.startswith("model name"):
            return line.split(":", 1)[1].strip()
    raise ValueError("missing CPU model")


def measure(work, frontend, backend, clang):
    machine = dict(line.split("=", 1) for line in capture([backend, "describe"]).splitlines())
    cc_version = capture([clang, "--version"]).splitlines()[0]
    if machine["llvm"] != LLVM_VERSION or f"clang version {LLVM_VERSION} " not in cc_version + " ":
        raise ValueError("expected the qualified LLVM and Clang versions")
    cpu = cpu_name()
    phases = {}

    def phase(name, args):
        log = work / "phase.json"
        result = subprocess.run([sys.executable, HERE / "measure.py", log, "--", *args],
                                cwd=work, check=True, stdout=subprocess.PIPE)
        phases[name] = json.loads(log.read_bytes())
        return result.stdout

    fixture = ROOT / "llvm/fixtures/S3Composition.vast"
    shutil.copyfile(fixture, work / "main.vast")
    (work / "Vastitas.toml").write_text('[package]\nname = "s3_composition"\nversion = "0.1.0"\n'
                                       'edition = "2026"\nroot = "main.vast"\n')
    target = ["--target-triple", machine["triple"], "--data-layout", machine["layout"]]
    publication = json.loads(phase("public_check_and_emission", [
        frontend, "check", "--manifest-path", work / "Vastitas.toml", "--llvm-proof-input", *target]))
    llvm = publication["llvm"]
    if llvm["kind"] != "library" or (llvm["triple"], llvm["layout"]) != (machine["triple"], machine["layout"]):
        raise ValueError("unexpected LLVM publication")
    module = work / "checked.ll"
    module.write_bytes(llvm["ir"].encode("ascii"))
    # The retained module uses the corpus target. Other hosts have their own header.
    corpus = ROOT / "llvm/src/s3-composition.ll"
    corpus_machine = json.loads((HERE / "results/macos-arm64/unary-table.json").read_bytes())["target"]
    if ir_target(machine) == ir_target(corpus_machine) and module.read_bytes() != corpus.read_bytes():
        raise ValueError("public S3 module differs from the corpus")
    revision = work / "revision.json"
    revision.write_text(json.dumps(publication["revision"], sort_keys=True, separators=(",", ":")))
    handoff = work / "handoff.ll"
    shutil.copyfile(module, handoff)
    phase("llvm_object", [backend, "emit", module, handoff, "llvm.o"])

    flags = ["-target", machine["triple"], "-std=c11", "-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror"]
    sdk = ["-isysroot", capture(["xcrun", "--show-sdk-path"])] if sys.platform == "darwin" else []
    for obj, source in [("caller.o", "S3LookupProbe.c"), ("plain_c.o", "S3Lookup.c")]:
        # Both arms define and call the symbol of the public module under the name in the C sources.
        phase("compile_" + obj, [clang, *sdk, *flags, "-Dvq_lookup2=" + exports(module)["composeArrow"],
                                 "-c", HERE / source, "-o", obj])
    programs = {arm: work / (arm + "-probe") for arm in ["llvm", "plain_c"]}
    axis = [0, 1, 2, 3, 4, 5, 6, 7, (1 << 32) - 1]
    perms = list(itertools.permutations(range(3)))
    expected = [perms.index(tuple(perms[g][i] for i in perms[f])) if g < 6 and f < 6 else axis[-1]
                for g, f in itertools.product(axis, repeat=2)]
    for arm, program in programs.items():
        phase("link_" + arm, [clang, *sdk, "-target", machine["triple"], "-fno-lto",
                              "caller.o", arm + ".o", "-o", program])
        if list(map(int, capture([program]).splitlines())) != expected:
            raise ValueError(f"{arm} disagrees with independent permutation composition")
    samples = [sample_pair(programs, count, scope) for count in (64, 8192, 1 << 22)
               for scope in ("prepared", "full")]
    sources = [fixture, HERE / "S3Lookup.c", HERE / "S3LookupProbe.c", Path(__file__), HERE / "measure.py",
               ROOT / "src/driver/llvm_backend.rs", HERE / "src/main.rs", HERE / "run.py", HERE / "Cargo.lock"]
    artifacts = [module, revision, work / "Vastitas.toml", work / "caller.o", work / "llvm.o", work / "plain_c.o",
                 *programs.values()]
    return {"source_function": "composeArrow", "target": machine, "cpu": cpu, "os": platform.system(),
            "os_release": platform.release(), "arch": platform.machine(), "threads": 1,
            "clang": cc_version, "c_flags": flags, "llvm_codegen": machine["codegen"],
            "system_sdk": capture(["xcrun", "--show-sdk-version"]) if sdk else None,
            "checked_abi_pairs": len(expected), "hash_algorithm": "sha256",
            "sources": {str(p.relative_to(ROOT)): digest(p) for p in sources},
            "tools": {"frontend": digest(frontend), "adapter": digest(backend), "clang": digest(clang)},
            "artifacts": {p.name: digest(p) for p in artifacts}, "phases": phases, "samples": samples}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("--frontend", "--backend", "--clang"):
        parser.add_argument(flag, required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vastitas-s3-timing-") as directory:
        report = measure(Path(directory), args.frontend.resolve(), args.backend.resolve(), args.clang.resolve())
    print(json.dumps(report, indent=2))
