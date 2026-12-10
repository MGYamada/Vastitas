#!/usr/bin/env python3
"""Time v0.1.0 workloads of the public LLVM preview against equivalent C (#753).

Each workload is a checked library. The public `vastitas check --llvm-proof-input`
prints its complete LLVM module, and the qualification adapter passes those
bytes to the libLLVM object generation of `build --llvm-preview` (the adapter
includes `src/driver/llvm_backend.rs`). One C probe calls the LLVM object and
the matched C control through the same foreign signature. Both arms are
compiled by the pinned Clang with the same flags, run single-threaded, and
alternate in every pair. The record keeps the phase times, the raw pairs, the
runtime call sites, the probe's result counter and the peak resident bytes, and
`verdict.py` judges every sample against `config/performance-budgets.toml`.
"""
import argparse
from dataclasses import dataclass
import itertools
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LLVM = HERE.parent / "llvm"
sys.path.insert(0, str(LLVM))
from run import ROOT, LEAN_COMMIT, LLVM_VERSION, capture, digest, linux_runtime_libraries  # noqa: E402
import verdict  # noqa: E402

SCHEMA = 1
PAIRS = 30
ARMS = ("llvm", "plain_c")
SCOPES = ("prepared", "full")


@dataclass(frozen=True)
class Workload:
    rows: tuple
    package: str
    kind: str
    fixture: str
    corpus: str
    probe: str
    control: str
    runtime: str | None
    counter: str
    # (inputs, passes): one pass calls the library once on every input.
    sizes: tuple


WORKLOADS = {
    "boxed-arithmetic": Workload(
        rows=("functions", "scalar-indexed"), package="boxed_arithmetic", kind="boxed-exact-library",
        fixture="llvm/fixtures/BoxedArithmetic.vast", corpus="llvm/src/boxed-arithmetic.ll",
        probe="experiments/compiler_validation/llvm/ExactArithmeticProbe.c",
        control="experiments/compiler_validation/llvm/ExactArithmetic.c",
        runtime="llvm/runtime/exact.c", counter="heap_results", sizes=((64, 4096), (1 << 18, 1))),
    "s3-composition": Workload(
        rows=("category",), package="s3_composition", kind="binary-lookup",
        fixture="llvm/fixtures/S3Composition.vast", corpus="llvm/src/s3-composition.ll",
        probe="experiments/compiler_validation/llvm/S3LookupProbe.c",
        control="experiments/compiler_validation/llvm/S3Lookup.c",
        runtime=None, counter="checksum", sizes=((64, 65536), (1 << 22, 1))),
}


def host_key():
    system = {"Linux": "linux", "Darwin": "macos"}[platform.system()]
    machine = {"x86_64": "x86_64", "AMD64": "x86_64", "arm64": "arm64", "aarch64": "arm64"}[platform.machine()]
    return f"{system}-{machine}"


def cpu_name():
    if sys.platform == "darwin":
        return capture(["sysctl", "-n", "machdep.cpu.brand_string"])
    for line in Path("/proc/cpuinfo").read_text().splitlines():
        if line.startswith("model name"):
            return line.split(":", 1)[1].strip()
    raise ValueError("missing CPU model")


def module_body(text):
    """The module without its two target header lines, which follow the host."""
    lines = text.split("\n")
    header = [line for line in lines[:2] if line.startswith("target ")]
    if len(header) != 2:
        raise ValueError("the module does not start with its target header")
    return "\n".join(lines[2:])


def runtime_call_sites(text):
    """Call instructions in the defined functions of the module, by callee."""
    sites = {}
    inside = False
    for line in text.splitlines():
        if line.startswith("define "):
            inside = True
        elif line == "}":
            inside = False
        elif inside:
            for callee in re.findall(r"\bcall\b[^@]*@([A-Za-z0-9_.$]+)\(", line):
                sites[callee] = sites.get(callee, 0) + 1
    return dict(sorted(sites.items()))


def s3_expected():
    axis = [0, 1, 2, 3, 4, 5, 6, 7, (1 << 32) - 1]
    perms = list(itertools.permutations(range(3)))
    return [perms.index(tuple(perms[g][i] for i in perms[f])) if g < 6 and f < 6 else axis[-1]
            for g, f in itertools.product(axis, repeat=2)]


def sample(work, programs, inputs, passes, scope, budgets):
    """Alternate both arms; the first pair warms them and is excluded."""
    rows = []
    counter = None
    for index in range(PAIRS + 1):
        order = list(ARMS) if index % 2 else list(reversed(ARMS))
        times = {}
        for arm in order:
            elapsed, value = map(int, capture([programs[arm], str(inputs), str(passes), scope], cwd=work).split())
            if elapsed <= 0 or (counter is not None and value != counter):
                raise ValueError("invalid timing sample or different result")
            counter = value
            times[arm] = elapsed
        if index:
            rows.append({"order": order, "elapsed_ns": times})
    judged = verdict.bulk_verdict([(r["elapsed_ns"]["llvm"] / 1e9, r["elapsed_ns"]["plain_c"] / 1e9) for r in rows],
                                  budgets, passes)
    return {"scope": scope, "inputs": inputs, "passes": passes, "calls": inputs * passes, "counter": counter,
            "raw_pairs": rows, **judged}


def measure(name, work, args, budgets):
    load = WORKLOADS[name]
    target = dict(line.split("=", 1) for line in capture([args.backend, "describe"]).splitlines())
    clang = capture([args.clang, "--version"]).splitlines()[0]
    if target["llvm"] != LLVM_VERSION:
        raise ValueError(f"expected the LLVM {LLVM_VERSION} adapter")
    if not args.smoke and f"clang version {LLVM_VERSION} " not in clang + " ":
        raise ValueError(f"timing needs Clang {LLVM_VERSION}, the version of the LLVM object generation")
    lean = args.lean_prefix
    if load.runtime and LEAN_COMMIT not in capture([lean / "bin/lean", "--version"]):
        raise ValueError("the Lean toolchain differs from the pin")
    phases = {}

    def phase(label, command, env=None):
        log = work / "phase.json"
        output = subprocess.run([sys.executable, LLVM / "measure.py", log, "--", *command], cwd=work, env=env,
                                check=True, stdout=subprocess.PIPE).stdout
        phases[label] = json.loads(log.read_bytes())
        return output

    manifest = work / "Vastitas.toml"
    manifest.write_text(f'[package]\nname = "{load.package}"\nversion = "0.1.0"\n'
                        'edition = "2026"\nroot = "main.vast"\n')
    shutil.copyfile(ROOT / load.fixture, work / "main.vast")
    phase("check", [args.frontend, "check", "--manifest-path", manifest])
    header = ["--target-triple", target["triple"], "--data-layout", target["layout"]]
    publication = json.loads(phase("check_and_emission", [
        args.frontend, "check", "--manifest-path", manifest, "--llvm-proof-input", *header]))
    module = publication["llvm"]
    if (module["kind"], module["triple"], module["layout"]) != (load.kind, target["triple"], target["layout"]):
        raise ValueError("unexpected LLVM profile or target")
    checked = work / "checked.ll"
    checked.write_bytes(module["ir"].encode("ascii"))
    if module_body(module["ir"]) != module_body((ROOT / load.corpus).read_text()):
        raise ValueError("the public module differs from the reviewed corpus module")
    revision = work / "revision.json"
    revision.write_text(json.dumps(publication["revision"], sort_keys=True, separators=(",", ":")))
    handoff = work / "handoff.ll"
    shutil.copyfile(checked, handoff)
    phase("llvm_object", [args.backend, "emit", checked, handoff, "llvm.o"])

    flags = ["-target", target["triple"], "-std=c11", "-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror"]
    sdk = ["-isysroot", capture(["xcrun", "--show-sdk-path"])] if sys.platform == "darwin" else []
    include = ["-isystem", str(lean / "include")] if load.runtime else []
    objects = [("probe", load.probe), ("plain_c", load.control)] + ([("runtime", load.runtime)] if load.runtime else [])
    for label, source in objects:
        phase("compile_" + label, [args.clang, *sdk, *flags, *include, "-c", ROOT / source, "-o", label + ".o"])
    programs = {arm: work / (arm + "-probe") for arm in ARMS}
    env, libraries = None, []
    if load.runtime and sys.platform.startswith("linux"):
        env = dict(os.environ, LEAN_CC="cc")
        libraries = ["-L" + str(linux_runtime_libraries(lean, work)), "-lm", "-lpthread"]
    for arm, program in programs.items():
        linked = ["probe.o", *(["runtime.o"] if load.runtime else []), arm + ".o"]
        if load.runtime:
            # The pinned leanc links the boxed integer runtime, as build --llvm-preview does.
            phase("link_" + arm, [lean / "bin/leanc", *sdk, *linked, *libraries, "-o", program], env=env)
        else:
            phase("link_" + arm, [args.clang, *sdk, "-target", target["triple"], "-fno-lto", *linked, "-o", program])
        output = phase("verify_" + arm, [program])
        if load.kind == "binary-lookup" and list(map(int, output.split())) != s3_expected():
            raise ValueError(f"{arm} disagrees with independent permutation composition")
    largest = max(load.sizes)
    for arm, program in programs.items():
        phase("execute_" + arm, [program, str(largest[0]), str(largest[1]), "prepared"])

    samples = [] if args.smoke else [sample(work, programs, inputs, passes, scope, budgets)
                                     for inputs, passes in load.sizes for scope in SCOPES]
    sources = [load.fixture, load.corpus, load.probe, load.control, *([load.runtime] if load.runtime else []),
               "experiments/compiler_validation/performance/harness.py",
               "experiments/compiler_validation/performance/verdict.py", "config/performance-budgets.toml",
               "experiments/compiler_validation/llvm/measure.py", "experiments/compiler_validation/llvm/run.py"]
    artifacts = [checked, revision, manifest, work / "llvm.o", work / "plain_c.o", *programs.values()]
    tools = {"frontend": digest(args.frontend), "llvm_adapter": digest(args.backend), "clang": digest(args.clang)}
    if load.runtime:
        tools["lean"] = digest(lean / "bin/lean")
    return {
        "schema": SCHEMA, "release": "0.1.0", "workload": name, "rows": list(load.rows), "smoke": args.smoke,
        "route": "check --llvm-proof-input, then the libLLVM object generation of build --llvm-preview",
        "host": {"key": host_key(), "system": platform.system(), "release": platform.release(),
                 "machine": platform.machine(), "cpu": cpu_name()},
        "threads": 1, "target": target, "clang": clang, "c_flags": flags,
        "system_sdk": capture(["xcrun", "--show-sdk-version"]) if sdk else None,
        "hash_algorithm": "sha256",
        "sources": {source: digest(ROOT / source) for source in sources},
        "tools": tools,
        "artifacts": {path.name: {"bytes": path.stat().st_size, "sha256": digest(path)} for path in artifacts},
        "phases": phases,
        "counters": {"runtime_call_sites": runtime_call_sites(module["ir"]), "result_counter": load.counter,
                     "peak_rss_bytes": {arm: phases["execute_" + arm]["max_child_rss_bytes"] for arm in ARMS},
                     "storage": "none: the library has no storage operation, so it copies and packs nothing"},
        "samples": samples,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("frontend", "backend", "clang", "lean-prefix"):
        parser.add_argument("--" + flag, required=True, type=lambda path: Path(path).resolve(strict=True))
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--workload", action="append", choices=sorted(WORKLOADS))
    parser.add_argument("--smoke", action="store_true",
                        help="check the results and phases without timing; any Clang; the record is not evidence")
    args = parser.parse_args()
    budgets = verdict.load()
    if PAIRS < budgets["minimum_pairs"]:
        raise SystemExit("the harness takes fewer pairs than the budget requires")
    args.output.mkdir(parents=True, exist_ok=True)
    for name in args.workload or sorted(WORKLOADS):
        with tempfile.TemporaryDirectory(prefix=f"vastitas-{name}-") as directory:
            record = measure(name, Path(directory), args, budgets)
        (args.output / f"{name}.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        for s in record["samples"]:
            print(f"{name} {s['scope']} {s['inputs']}x{s['passes']}: ratio {s['median_ratio']:.3f} "
                  f"[{s['interval'][0]:.3f}, {s['interval'][1]:.3f}] {s['verdict']}")
        print(f"{name}: {'smoke' if args.smoke else 'timed'} record written")


if __name__ == "__main__":
    main()
