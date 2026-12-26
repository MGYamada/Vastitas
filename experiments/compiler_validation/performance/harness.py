#!/usr/bin/env python3
"""Time v0.1.0 workloads of the public LLVM preview against equivalent C (#753).

A library workload is a checked library. The public `vastitas check
--llvm-proof-input` prints its complete LLVM module, and `vastitas-llvm` passes
those bytes to the same libLLVM object generation as `build --llvm-preview`
(`cli/LLVM.lean` and `src/driver/llvm_backend.rs` select the same target and
code generation level). One C probe calls the LLVM object and the matched C
control through the same foreign signature.

A program workload is a closed storage executable, which exports no other
entry. The public `vastitas build --llvm-preview` builds it with the pinned
Clang as its native compiler, and the plain-C program of `storage_gemm.py`,
`storage_tree.py` or `storage_reuse.py` is built by the same Clang with the
flags of the build's GEMM adapter. GEMM and tree programs link the pinned
OpenBLAS in both arms; reuse programs only copy and link none. Each pair runs
both arms with the fewer and the more calls: the process scope times one
whole run, and the reuse scope is the difference, the calls on prepared
buffers without process start or allocation.

A program of the resources row also runs each arm once more at both numbers
of calls, untimed, under the preloaded allocation counter of
`AllocationCounter.c`. Its allocations, their peak and the bytes still live at
exit must not depend on the number of calls, and the LLVM program must retain
no more bytes than the C program.

Both arms run single-threaded and alternate in every pair. The record keeps
the phase times, the raw pairs, the runtime call sites, the counters and the
peak resident bytes, and `verdict.py` judges every sample against
`config/performance-budgets.toml`.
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
import time

HERE = Path(__file__).resolve().parent
LLVM = HERE.parent / "llvm"
sys.path.insert(0, str(LLVM))
from run import ROOT, LEAN_COMMIT, LLVM_VERSION, capture, digest, linux_runtime_libraries  # noqa: E402
from run_library import exports  # noqa: E402
import storage_gemm  # noqa: E402
import storage_reuse  # noqa: E402
import storage_tree  # noqa: E402
import verdict  # noqa: E402

SCHEMA = 1
# Timed pairs of each sample, after WARMUP_PAIRS untimed ones (#1034).
PAIRS = 60
WARMUP_PAIRS = 3
ARMS = ("llvm", "plain_c")
PEAK_MEMORY = "experiments/compiler_validation/performance/PeakMemory.c"
SCOPES = ("prepared", "full")


@dataclass(frozen=True)
class Workload:
    rows: tuple
    package: str
    # The public function, and its name in the C sources.
    function: str
    c_name: str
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
        rows=("functions", "scalar-indexed"), package="boxed_arithmetic", function="quotient", c_name="vq_exact",
        fixture="llvm/fixtures/BoxedArithmetic.vast", corpus="llvm/src/boxed-arithmetic.ll",
        probe="experiments/compiler_validation/llvm/ExactArithmeticProbe.c",
        control="experiments/compiler_validation/llvm/ExactArithmetic.c",
        runtime="llvm/runtime/exact.c", counter="heap_results", sizes=((64, 4096), (1 << 18, 1))),
    "s3-composition": Workload(
        rows=("category",), package="s3_composition", function="composeArrow", c_name="vq_lookup2",
        fixture="llvm/fixtures/S3Composition.vast", corpus="llvm/src/s3-composition.ll",
        probe="experiments/compiler_validation/llvm/S3LookupProbe.c",
        control="experiments/compiler_validation/llvm/S3Lookup.c",
        runtime=None, counter="checksum", sizes=((64, 65536), (1 << 22, 1))),
}


@dataclass(frozen=True)
class Program:
    rows: tuple
    # The module that generates both programs: storage_gemm, storage_tree or storage_reuse.
    shape: str
    kind: str
    # GEMM (m, n, k): C (m x n) accumulates A (m x k) B (k x n).
    # Tree (i, k, j, a, b): T[i,k,j] A[k,a] B[j,b] -> C[i,a,b].
    # Reuse (rows, columns): the view that each call copies twice.
    dims: tuple
    # The fewer and the more GEMM calls or trees of the two builds of each arm.
    calls: tuple = (1, 9)
    counter: str = "exit_status"

    @property
    def generator(self):
        return SHAPES[self.shape].generator

    @property
    def blas(self):
        return SHAPES[self.shape].blas

    def work(self):
        """The work of one call, the `inputs` of a sample: scalar multiply-adds or copied cells."""
        return SHAPES[self.shape].work(self.dims)

    @property
    def allocation(self):
        """A resources program also counts its heap allocations at both numbers of calls."""
        return "resources" in self.rows


@dataclass(frozen=True)
class Shape:
    generator: object
    # Whether both arms link OpenBLAS.
    blas: bool
    work: object


# The committed records pin the generators' sources, so these facts live here.
SHAPES = {"storage_gemm": Shape(storage_gemm, True, storage_gemm.multiply_adds),
          "storage_tree": Shape(storage_tree, True, storage_tree.multiply_adds),
          "storage_reuse": Shape(storage_reuse, storage_reuse.BLAS, storage_reuse.work)}
GEMM_DIMS = (768, 640, 512)
TREE_DIMS = (64, 96, 80, 128, 144)
REUSE_DIMS = (4096, 1536)
PROGRAMS = {
    **{f"gemm-{kind[:3].lower()}-{kind[4:6].lower()}": Program(("numerical", "tensor"), "storage_gemm", kind, GEMM_DIMS)
       for kind in storage_gemm.KINDS},
    **{f"tree-{kind[:3].lower()}-{kind[4:6].lower()}": Program(("tensor",), "storage_tree", kind, TREE_DIMS)
       for kind in storage_tree.KINDS},
    **{f"reuse-{kind[:3].lower()}-{kind[4:6].lower()}": Program(("resources",), "storage_reuse", kind, REUSE_DIMS)
       for kind in storage_reuse.KINDS},
}
ALLOCATION_FIELDS = ("allocations", "frees", "allocated_bytes", "peak_live_bytes", "retained_bytes")


@dataclass(frozen=True)
class Edition:
    """A public package whose checking and both proof modes are timed against absolute budgets."""
    rows: tuple
    # The source of the package's only file, main.vast.
    fixture: str
    # The integer result that both modes prove.
    result: str
    # Rounds of check, fast and official; the verdict needs at least five times each.
    rounds: int = 5


EDITIONS = {
    "edition-boxed-program": Edition(("edition-verification",), "llvm/fixtures/BoxedProgram.vast",
                                     "-226854911280625642308916404954512140972"),
}
# The fields that both modes must give alike: they seal one certificate for one module and input.
SEALED = ("llvm_sha256", "revision_sha256", "certificate", "bytes", "functions", "exported_declarations",
          "physical_inputs", "integer_result")
VERIFIERS = {"fast": "nanoda 0.4.19", "official": "Lean 4.35.0 leanchecker"}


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
    """Alternate both arms; the warm-up pairs are excluded."""
    rows = []
    counter = None
    for index in range(1 - WARMUP_PAIRS, PAIRS + 1):
        order = list(ARMS) if index % 2 else list(reversed(ARMS))
        times = {}
        for arm in order:
            elapsed, value = map(int, capture([programs[arm], str(inputs), str(passes), scope], cwd=work).split())
            if elapsed <= 0 or (counter is not None and value != counter):
                raise ValueError("invalid timing sample or different result")
            counter = value
            times[arm] = elapsed
        if index > 0:
            rows.append({"order": order, "elapsed_ns": times})
    judged = verdict.bulk_verdict([(r["elapsed_ns"]["llvm"] / 1e9, r["elapsed_ns"]["plain_c"] / 1e9) for r in rows],
                                  budgets, passes)
    return {"scope": scope, "inputs": inputs, "passes": passes, "calls": inputs * passes, "counter": counter,
            "raw_pairs": rows, **judged}


def peak_launcher(clang, sdk, work):
    """Build the small program that reports the peak memory of another one (#1210)."""
    launcher = work / "peak-memory"
    subprocess.run([clang, *sdk, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", ROOT / PEAK_MEMORY, "-o", launcher],
                   check=True)
    return launcher


def peak_bytes(launcher, command):
    """The peak resident bytes of one more run, which no sample times."""
    return int(capture([launcher, *command]))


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
    if (module["kind"], module["triple"], module["layout"]) != ("library", target["triple"], target["layout"]):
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
    # Both arms define and call the symbol of the public module under the name in the C sources.
    rename = f"-D{load.c_name}={exports(checked)[load.function]}"
    for label, source in objects:
        phase("compile_" + label, [args.clang, *sdk, *flags, *include, rename, "-c", ROOT / source, "-o", label + ".o"])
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
        if load.counter == "checksum" and list(map(int, output.split())) != s3_expected():
            raise ValueError(f"{arm} disagrees with independent permutation composition")
    largest = max(load.sizes)
    launcher = peak_launcher(args.clang, sdk, work)
    for arm, program in programs.items():
        command = [program, str(largest[0]), str(largest[1]), "prepared"]
        phase("execute_" + arm, command)
        phases["execute_" + arm]["max_child_rss_bytes"] = peak_bytes(launcher, command)

    samples = [] if args.smoke else [sample(work, programs, inputs, passes, scope, budgets)
                                     for inputs, passes in load.sizes for scope in SCOPES]
    sources = [load.fixture, load.corpus, load.probe, load.control, *([load.runtime] if load.runtime else []),
               PEAK_MEMORY, "experiments/compiler_validation/performance/harness.py",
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


def program_order(index, calls):
    """The four runs of pair `index`: both arms with one number of calls, then both with the other.

    The runs that the process scope compares are adjacent, and each arm's two
    runs are two places apart. The arms and the numbers of calls alternate
    from one pair to the next (#1034)."""
    arms = list(ARMS) if index % 2 else list(reversed(ARMS))
    counts = list(calls) if index % 2 else list(reversed(calls))
    return [[arm, count] for count in counts for arm in arms]


def time_programs(programs, calls):
    """Alternate both arms, each with the fewer and the more calls; drop the warm-up pairs."""
    runs = []
    for index in range(1 - WARMUP_PAIRS, PAIRS + 1):
        order = program_order(index, calls)
        elapsed = {arm: {} for arm in ARMS}
        for arm, count in order:
            start = time.perf_counter_ns()
            result = subprocess.run([programs[(arm, count)]], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            elapsed[arm][str(count)] = time.perf_counter_ns() - start
            if result.returncode != 0:
                raise ValueError(f"{arm} with {count} calls failed its exact check")
        if index > 0:
            runs.append({"order": order, "elapsed_ns": elapsed})
    return runs


def program_samples(runs, load, budgets):
    """The process and reuse samples that the alternating runs determine."""
    low, high = load.calls
    scopes = [("process", 1, lambda e: e[str(low)]), ("reuse", high - low, lambda e: e[str(high)] - e[str(low)])]
    samples = []
    for scope, passes, value in scopes:
        rows = [{"order": [arm for arm, _ in run["order"][:len(ARMS)]],
                 "elapsed_ns": {arm: value(run["elapsed_ns"][arm]) for arm in ARMS}} for run in runs]
        if all(t > 0 for row in rows for t in row["elapsed_ns"].values()):
            judged = verdict.bulk_verdict([(r["elapsed_ns"]["llvm"] / 1e9, r["elapsed_ns"]["plain_c"] / 1e9)
                                           for r in rows], budgets, passes)
        else:
            # A run with more calls that is not slower: noise exceeds the extra calls,
            # so the per-call cost is unresolved and the sample cannot pass.
            judged = {"median_ratio": None, "interval": None, "c_median_seconds": None,
                      "c_median_pass_seconds": None, "budget": budgets["bulk"]["ratio"], "verdict": "inconclusive"}
        samples.append({"scope": scope, "inputs": load.work(), "passes": passes,
                        "calls": passes, "counter": 0,
                        "raw_pairs": rows, **judged})
    return samples


def count_allocations(work, programs, load, clang, sdk, env, phase):
    """Run both arms once more at each number of calls under the allocation counter.

    These runs are not timed. The counter is preloaded with LD_PRELOAD on Linux
    and DYLD_INSERT_LIBRARIES on macOS and writes one report per run."""
    darwin = sys.platform == "darwin"
    library = work / ("libcount.dylib" if darwin else "libcount.so")
    phase("compile_allocation_counter", [clang, *sdk, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                                         "-dynamiclib" if darwin else "-shared", "-fPIC",
                                         ROOT / storage_reuse.ALLOCATION_COUNTER, "-o", library])
    reports = {}
    for arm in ARMS:
        for count in load.calls:
            report = work / f"allocation-{arm}-{count}.json"
            preload = {"DYLD_INSERT_LIBRARIES" if darwin else "LD_PRELOAD": str(library),
                       "VASTITAS_ALLOCATION_REPORT": str(report)}
            result = subprocess.run([programs[(arm, count)]], env={**env, **preload},
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            if result.returncode != 0:
                raise ValueError(f"{arm} with {count} calls failed under the allocation counter")
            counted = json.loads(report.read_text())
            if set(counted) != set(ALLOCATION_FIELDS):
                raise ValueError(f"the allocation counter reported {sorted(counted)}")
            reports.setdefault(arm, {})[str(count)] = counted
    return {"method": "preloaded counter of every C-library allocation in one untimed run of each program; "
                      "usable bytes as the host allocator reports them",
            "arms": reports}


def measure_program(name, work, args, budgets):
    load = PROGRAMS[name]
    generator = load.generator
    if load.blas and args.openblas_prefix is None:
        raise ValueError(f"{name} needs --openblas-prefix")
    target = dict(line.split("=", 1) for line in capture([args.backend, "describe"]).splitlines())
    clang = capture([args.clang, "--version"]).splitlines()[0]
    if target["llvm"] != LLVM_VERSION:
        raise ValueError(f"expected the LLVM {LLVM_VERSION} adapter")
    if not args.smoke and f"clang version {LLVM_VERSION} " not in clang + " ":
        raise ValueError(f"timing needs Clang {LLVM_VERSION}, the version of the LLVM object generation")
    env = dict(os.environ)
    sdk = []
    if sys.platform == "darwin":
        env["SDKROOT"] = capture(["xcrun", "--show-sdk-path"])
        sdk = ["-isysroot", env["SDKROOT"]]
    phases = {}

    def phase(label, command):
        log = work / "phase.json"
        output = subprocess.run([sys.executable, LLVM / "measure.py", log, "--", *command], cwd=work, env=env,
                                check=True, stdout=subprocess.PIPE).stdout
        phases[label] = json.loads(log.read_bytes())
        return output

    low, high = load.calls
    manifests = {count: generator.package(work / f"vast-{count}", load.kind, load.dims, count)
                 for count in load.calls}
    phase("check", [args.frontend, "check", "--manifest-path", manifests[high]])
    header = ["--target-triple", target["triple"], "--data-layout", target["layout"]]
    publication = json.loads(phase("check_and_emission", [
        args.frontend, "check", "--manifest-path", manifests[high], "--llvm-proof-input", *header]))
    module = publication["llvm"]
    if (module["kind"], module["runtime"], module["triple"], module["layout"]) != (
            "program", ["storage", "gemm"] if load.blas else ["storage"], target["triple"], target["layout"]):
        raise ValueError("unexpected LLVM profile or target")
    sites = runtime_call_sites(module["ir"])
    if any(sites.get(name, 0) != count for name, count in generator.call_sites(load.kind, load.dims, high).items()):
        raise ValueError(f"the checked module makes other storage calls: {sites}")
    checked = work / "checked.ll"
    checked.write_bytes(module["ir"].encode("ascii"))
    handoff = work / "handoff.ll"
    shutil.copyfile(checked, handoff)
    phase("llvm_object", [args.backend, "emit", checked, handoff, "llvm.o"])

    prefix = args.openblas_prefix if load.blas else None
    blas = [prefix / "lib/libopenblas.a", prefix / "include/cblas.h"] if prefix else []
    # The flags with which build --llvm-preview compiles its GEMM adapter.
    flags = ["-std=c11", "-O3", "-ffp-contract=off", "-fno-fast-math"]
    programs = {}
    for count in load.calls:
        programs[("llvm", count)] = work / f"llvm-{count}"
        provider = ["--openblas-prefix", prefix] if prefix else []
        phase(f"build_llvm_{count}", [args.frontend, "build", "--manifest-path", manifests[count], "--llvm-preview",
                                      *provider, "--native-cc", args.clang, "-o", programs[("llvm", count)]])
        case = work / f"c-{count}"
        case.mkdir()
        (case / "case.h").write_text(generator.c_header(load.kind, load.dims, count))
        programs[("plain_c", count)] = work / f"plain_c-{count}"
        library = ["-I", prefix / "include", ROOT / generator.C_PROGRAM, prefix / "lib/libopenblas.a",
                   "-pthread", "-lm"] if prefix else [ROOT / generator.C_PROGRAM]
        phase(f"build_plain_c_{count}", [args.clang, *sdk, *flags, "-Wall", "-Wextra", "-Werror",
                                         "-I", case, *library, "-o", programs[("plain_c", count)]])
    launcher = peak_launcher(args.clang, sdk, work)
    for arm in ARMS:
        # Exit status 0 means the exact checked cells matched after the most calls.
        phase("execute_" + arm, [programs[(arm, high)]])
        phases["execute_" + arm]["max_child_rss_bytes"] = peak_bytes(launcher, [programs[(arm, high)]])
    allocation = count_allocations(work, programs, load, args.clang, sdk, env, phase) if load.allocation else None

    runs = [] if args.smoke else time_programs(programs, load.calls)
    samples = [] if args.smoke else program_samples(runs, load, budgets)
    sources = [*generator.SOURCES, PEAK_MEMORY, "experiments/compiler_validation/performance/harness.py",
               "experiments/compiler_validation/performance/verdict.py", "config/performance-budgets.toml",
               "experiments/compiler_validation/llvm/measure.py", "experiments/compiler_validation/llvm/run.py"]
    artifacts = [checked, *programs.values()]
    counters = {"runtime_call_sites": sites, "result_counter": load.counter,
                "peak_rss_bytes": {arm: phases["execute_" + arm]["max_child_rss_bytes"] for arm in ARMS},
                "storage": generator.declared(load.kind, load.dims)}
    if allocation is not None:
        counters["allocation"] = allocation
    return {
        "schema": SCHEMA, "release": "0.1.0", "workload": name, "rows": list(load.rows), "smoke": args.smoke,
        "route": ("build --llvm-preview with the pinned Clang and OpenBLAS; one process per run" if prefix
                  else "build --llvm-preview with the pinned Clang; one process per run"),
        "host": {"key": host_key(), "system": platform.system(), "release": platform.release(),
                 "machine": platform.machine(), "cpu": cpu_name()},
        "threads": 1, "target": target, "clang": clang, "c_flags": flags,
        "system_sdk": capture(["xcrun", "--show-sdk-version"]) if sdk else None,
        "hash_algorithm": "sha256",
        "sources": {source: digest(ROOT / source) for source in sources},
        "tools": {"frontend": digest(args.frontend), "llvm_adapter": digest(args.backend), "clang": digest(args.clang),
                  **{"openblas/" + path.name: digest(path) for path in blas}},
        "artifacts": {path.name: {"bytes": path.stat().st_size, "sha256": digest(path)} for path in artifacts},
        "phases": phases,
        "counters": counters,
        "runs": runs,
        "samples": samples,
    }


def edition_order(round_index):
    """Alternate the order of the three phases from one round to the next."""
    return list(verdict.PHASES) if round_index % 2 == 0 else list(reversed(verdict.PHASES))


def edition_samples(rounds, budgets):
    """The wall times of each phase over all rounds, judged against the absolute budgets."""
    times = {phase: [r["phases"][phase]["wall_seconds"] for r in rounds] for phase in verdict.PHASES}
    judged = verdict.absolute_verdict(times, budgets)
    return {phase: {"times": times[phase], **judged[phase]} for phase in verdict.PHASES}


def measure_edition(name, work, args, budgets):
    """Time the public check and both proof modes of one package, in alternating rounds.

    `check --mode` proves and replays the LLVM module for the target of the host,
    without code generation, linking or execution. Each round keeps the wall,
    user and system time of each command and the time of every Lean worker that
    the mode reports in its receipt."""
    load = EDITIONS[name]
    target = dict(line.split("=", 1) for line in capture([args.backend, "describe"]).splitlines())
    if target["llvm"] != LLVM_VERSION:
        raise ValueError(f"expected the LLVM {LLVM_VERSION} adapter")
    if LEAN_COMMIT not in capture([args.lean_prefix / "bin/lean", "--version"]):
        raise ValueError("the Lean toolchain differs from the pin")
    package = work / "app"
    package.mkdir()
    manifest = package / "Vastitas.toml"
    manifest.write_text('[package]\nname = "app"\nversion = "0.1.0"\nedition = "2026"\nroot = "main.vast"\n')
    shutil.copyfile(ROOT / load.fixture, package / "main.vast")
    header = ["--target-triple", target["triple"], "--data-layout", target["layout"]]
    commands = {"check": [args.frontend, "check", "--manifest-path", manifest],
                **{mode: [args.frontend, "check", "--manifest-path", manifest, f"--mode={mode}", *header]
                   for mode in VERIFIERS}}
    rounds, sealed = [], {}
    for index in range(1 if args.smoke else load.rounds):
        order = edition_order(index)
        phases = {}
        for phase in order:
            log = work / "phase.json"
            output = subprocess.run([sys.executable, LLVM / "measure.py", log, "--", *commands[phase]], cwd=work,
                                    check=True, stdout=subprocess.PIPE).stdout
            measured = json.loads(log.read_bytes())
            if phase in VERIFIERS:
                receipt = json.loads(output)
                if (receipt.get("status"), receipt.get("mode"), receipt.get("verifier"),
                        receipt.get("official_kernel_checked"), receipt.get("public_source_program_checked"),
                        receipt.get("integer_result")) != ("passed", phase, VERIFIERS[phase], phase == "official",
                                                            True, load.result):
                    raise ValueError(f"{phase} did not certify the expected program")
                sealed.setdefault(phase, {key: receipt[key] for key in SEALED})
                if {key: receipt[key] for key in SEALED} != sealed[phase]:
                    raise ValueError(f"{phase} sealed another certificate in a later round")
                measured["workers"] = [{key: worker[key] for key in ("phase", "wall_seconds", "user_seconds",
                                                                    "system_seconds", "peak_rss_bytes")}
                                       for worker in [*receipt["authority_closure"]["export_measurements"],
                                                      *receipt["phases"]]]
            phases[phase] = measured
        rounds.append({"order": order, "phases": phases})
    if sealed["fast"] != sealed["official"]:
        raise ValueError("the two modes sealed different certificates")
    samples = {} if args.smoke else edition_samples(rounds, budgets)
    sources = [load.fixture, "experiments/compiler_validation/performance/harness.py",
               "experiments/compiler_validation/performance/verdict.py", "config/performance-budgets.toml",
               "experiments/compiler_validation/llvm/measure.py"]
    nanoda = args.lean_prefix / "bin/nanoda_bin"
    return {
        "schema": SCHEMA, "release": "0.1.0", "workload": name, "rows": list(load.rows), "smoke": args.smoke,
        "route": "public check, check --mode=fast and check --mode=official of one package, in alternating rounds; "
                 "the frontend is the debug build that the relocatable distribution packages",
        "host": {"key": host_key(), "system": platform.system(), "release": platform.release(),
                 "machine": platform.machine(), "cpu": cpu_name()},
        "target": target, "hash_algorithm": "sha256",
        "sources": {source: digest(ROOT / source) for source in sources},
        "tools": {"frontend": digest(args.frontend), "lean": digest(args.lean_prefix / "bin/lean"),
                  "leanchecker": digest(args.lean_prefix / "bin/leanchecker"), "nanoda_bin": digest(nanoda)},
        "sealed": sealed["official"],
        "rounds": rounds,
        "samples": samples,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("frontend", "backend", "clang", "lean-prefix"):
        parser.add_argument("--" + flag, required=True, type=lambda path: Path(path).resolve(strict=True))
    parser.add_argument("--openblas-prefix", type=lambda path: Path(path).resolve(strict=True),
                        help="pinned sequential LP64 OpenBLAS 0.3.34, required by the GEMM and tree programs")
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--workload", action="append", choices=sorted([*WORKLOADS, *PROGRAMS, *EDITIONS]))
    parser.add_argument("--smoke", action="store_true",
                        help="check the results and phases without timing; any Clang; the record is not evidence")
    args = parser.parse_args()
    budgets = verdict.load()
    if PAIRS < budgets["minimum_pairs"]:
        raise SystemExit("the harness takes fewer pairs than the budget requires")
    args.output.mkdir(parents=True, exist_ok=True)
    for name in args.workload or sorted([*WORKLOADS, *PROGRAMS, *EDITIONS]):
        with tempfile.TemporaryDirectory(prefix=f"vastitas-{name}-") as directory:
            run = measure_program if name in PROGRAMS else measure_edition if name in EDITIONS else measure
            record = run(name, Path(directory), args, budgets)
        (args.output / f"{name}.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        if name in EDITIONS:
            for phase, s in record["samples"].items():
                print(f"{name} {phase}: median {s['median_seconds']:.1f} s "
                      f"[{s['interval'][0]:.1f}, {s['interval'][1]:.1f}] of {s['budget']} s {s['verdict']}")
        else:
            for s in record["samples"]:
                ratio = ("unresolved" if s["median_ratio"] is None else
                         f"{s['median_ratio']:.3f} [{s['interval'][0]:.3f}, {s['interval'][1]:.3f}]")
                print(f"{name} {s['scope']} {s['inputs']}x{s['passes']}: ratio {ratio} {s['verdict']}")
        print(f"{name}: {'smoke' if args.smoke else 'timed'} record written")


if __name__ == "__main__":
    main()
