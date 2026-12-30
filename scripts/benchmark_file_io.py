#!/usr/bin/env python3
"""Compare native file I/O and equivalent C, including process startup.

Check bytes after every run. Measure RSS and direct allocation/copy calls in
separate executions. The copy case uses fixed-size storage at every input size.
"""
import argparse
import filecmp
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "fixtures" / "file-io"
# Match the paired sampling convention in docs/storage-ownership.md.
# This diagnostic is also shipped without the experiments/ directory.
BOOTSTRAP = dict(resamples=5000, seed=753, confidence=0.95, minimum_pairs=12)
SIZES = [0, 8191, 8192, 8193, 65535, 65536, 65537, 2**20, 64 * 2**20 + 1, 128 * 2**20]
CFLAGS = ["-O3", "-std=c11", "-Wall", "-Wextra", "-Werror"]
COUNTERS = ["allocations", "allocated_bytes", "copies", "copied_bytes"]
INTERPOSE = {
    "malloc": "count_malloc",
    "lean_alloc_object": "count_object",
    "lean_alloc_small_object_core": "count_small",
    "llvm.memcpy.p0.p0.i64": "count_copy",
    "llvm.memmove.p0.p0.i64": "count_copy",
}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def configuration(compiler):
    cpu = platform.machine()
    if sys.platform == "darwin":
        cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    elif sys.platform == "linux":
        info = Path("/proc/cpuinfo").read_text()
        model = re.search(r"^model name\s*:\s*(.+)", info, re.MULTILINE)
        if model:
            cpu = model[1]
    cc = os.environ.get("CC", "cc")
    version = subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
    revision = None
    if (ROOT / ".git").exists():
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    return dict(revision=revision, compiler_sha256=digest(compiler),
                lean=(ROOT / "lean-toolchain").read_text().strip(),
                cpu=cpu, os_release=platform.release(), libc=platform.libc_ver(),
                c_compiler=version, c_flags=CFLAGS, instrumentation_linker="leanc -O2",
                input="Python random.Random(1).randbytes, 1 MiB chunks, reset for each size",
                io="one synchronous thread, POSIX regular files, cached, no fsync",
                allocators=["malloc", "lean_alloc_object", "lean_alloc_small_object_core"],
                warmup="one instrumented run and one RSS run per implementation",
                order="alternate Vastitas/C and C/Vastitas each round",
                paired_bootstrap=BOOTSTRAP, harness_sha256=digest(Path(__file__)))


def timed_program(program, mode):
    """Put the markers in the caller so that the production runtime object is unchanged."""
    start, stop = {"whole": ("fs_read", "fs_write"), "copy": ("copy", "flush")}[mode]
    lines = program.splitlines()
    for key, marker, offset in ((start, "begin", 0), (stop, "end", 1)):
        symbol = f"call ptr @vastitas_io_file_{key}_v1("
        sites = [i for i, line in enumerate(lines) if symbol in line]
        if len(sites) != 1:
            raise RuntimeError(f"expected one {key} call in {mode}, found {len(sites)}")
        lines.insert(sites[0] + offset, f"  call void @measure_{marker}()")
        lines.append(f"declare void @measure_{marker}()")
    return "\n".join(lines) + "\n"


def build(compiler, work, mode, records, evidence):
    cc = [os.environ.get("CC", "cc"), *CFLAGS]
    wrapper = work / "observe"
    wrapper.write_text("""#!/bin/sh
set -eu
for arg do
  case "$arg" in */runtime.o)
    d=$(dirname "$arg")
    cp "$d/runtime.ll" "$d/program.ll" "$d/runtime.o" "$d/program.o" "$OBSERVE/" ;;
  esac
done
exec "$BENCH_CC" "$@"
""")
    wrapper.chmod(0o700)
    src = [FIXTURE / (mode + ".vast"), "--dep", f"monad={ROOT / 'monad'}"]
    native = work / "vast"
    c = work / "c"
    env = {**os.environ, "OBSERVE": str(work), "BENCH_CC": cc[0]}
    baseline = [*cc, f"-DWHOLE={int(mode == 'whole')}", f"-DIDLE={int(mode == 'idle')}",
                FIXTURE / "baseline.c"]
    counted = work / "instrumented.ll"
    obj = work / "count.o"
    for args in ([compiler, "check", *src],
                 [compiler, "build", *src, "--native-cc", wrapper, "-o", native],
                 [*baseline, "-o", c],
                 [*baseline, "-DCOUNTERS", FIXTURE / "count.c", "-o", work / "c-count"],
                 [*cc, "-DVASTITAS", "-c", FIXTURE / "count.c", "-o", obj]):
        subprocess.run(args, cwd=ROOT, env=env, check=True, timeout=180, stdout=subprocess.DEVNULL)
    ir = (work / "runtime.ll").read_text()
    for name, target in INTERPOSE.items():
        if f"@{name}(" not in ir:
            raise RuntimeError(f"missing runtime entry {name}")
        ir = ir.replace(f"@{name}(", f"@{target}(")
    # memcpy and memmove have an identical signature after interposition.
    lines = ir.splitlines(keepends=True)
    decl = next(line for line in lines if line.startswith("declare void @count_copy("))
    if lines.count(decl) != 2:
        raise RuntimeError("unexpected copy declarations")
    lines.remove(decl)
    counted.write_text("".join(lines))
    subprocess.run(["leanc", "-O2", counted, work / "program.o", obj, "-o", work / "vast-count"],
                   cwd=ROOT, check=True, timeout=180)
    generated = ["program.ll", "runtime.ll", "instrumented.ll"]
    native_files = ["program.o", "runtime.o", "vast", "c", "vast-count", "c-count"]
    if mode != "idle":
        caller = work / "timed.ll"
        caller.write_text(timed_program((work / "program.ll").read_text(), mode))
        timer = FIXTURE / "timing.c"
        for args in ([*baseline, "-DMEASURE", timer, "-o", work / "c-api"],
                     [*cc, "-c", timer, "-o", work / "timer.o"],
                     ["leanc", "-O2", caller, work / "runtime.o", work / "timer.o", "-o", work / "vast-api"]):
            subprocess.run(args, cwd=ROOT, check=True, timeout=180)
        generated.append("timed.ll")
        native_files.extend(["c-api", "vast-api"])
    source_files = [mode + ".vast", "baseline.c", "count.c", "timing.c"]
    records[mode] = {name: digest(FIXTURE / name) for name in source_files}
    records[mode].update({name: digest(work / name) for name in generated + native_files})
    if evidence:
        target = evidence / mode
        target.mkdir(parents=True, exist_ok=True)
        for directory, names in ((work, generated), (FIXTURE, source_files)):
            for name in names:
                (target / name).write_bytes((directory / name).read_bytes())
    return native, c


def seed(work, size):
    # Different blocks must not mask a repeated or reordered transfer.
    generator = random.Random(1)
    with (work / "input").open("wb") as out:
        while size:
            size -= out.write(generator.randbytes(min(size, 2**20)))


def memcheck_report(log):
    """Keep the live runtime footprint visible, including possible leaks."""
    def count(label, suffix):
        found = re.search(re.escape(label) + r":\s+([0-9,]+) " + suffix, log)
        if not found:
            raise RuntimeError(f"missing {label} in Memcheck report")
        return int(found[1].replace(",", ""))

    if count("ERROR SUMMARY", "errors?") != 0:
        raise RuntimeError("Memcheck reported an error")
    report = {name.replace(" ", "_") + "_bytes": count(name, "bytes?")
              for name in ("definitely lost", "indirectly lost", "possibly lost", "still reachable")}
    report["open_fds"] = count("FILE DESCRIPTORS", "open")
    if report["definitely_lost_bytes"] or report["indirectly_lost_bytes"]:
        raise RuntimeError("Memcheck found leaked memory")
    return report


def check_footprint(mode, sample, control):
    for field in ("open_fds", "possibly_lost_bytes"):
        if sample[field] > control[field]:
            raise RuntimeError(f"{mode} increased {field}: {sample} vs {control}")


def execute(exe, kind="timed", idle=False):
    work = exe.parent
    output = work / "output"
    # Begin each execution with the same pre-existing, nonempty destination.
    previous = b"previous output"
    output.write_bytes(previous)
    cmd = [exe]
    if kind == "rss":
        flags = ["-l"] if sys.platform == "darwin" else ["-f", "%M"]
        cmd = ["/usr/bin/time", *flags, exe]
    elif kind == "valgrind":
        cmd = ["valgrind", "--track-fds=yes", "--error-exitcode=91", "--leak-check=full", "--track-origins=yes",
               "--show-leak-kinds=all", "--errors-for-leak-kinds=definite,indirect", exe]
    elif kind in ("count", "api"):
        cmd = [work / (exe.name + "-" + kind)]
    env = {**os.environ, "LC_ALL": "C"}
    start = perf_counter_ns()
    outcome = subprocess.run(cmd, cwd=work, capture_output=True, env=env, timeout=120)
    elapsed = (perf_counter_ns() - start) / 1e6
    if outcome.returncode or outcome.stdout or (kind == "timed" and outcome.stderr):
        raise RuntimeError(f"{cmd}: status {outcome.returncode}, {outcome.stdout!r}, {outcome.stderr!r}")
    filecmp.clear_cache()
    valid = output.read_bytes() == previous if idle else filecmp.cmp(work / "input", output, shallow=False)
    if not valid:
        raise RuntimeError(f"output differs for {cmd}")
    if kind == "rss":
        if sys.platform == "darwin":
            match = re.search(rb"(\d+)\s+maximum resident set size", outcome.stderr)
            if not match:
                raise RuntimeError(f"missing RSS report {outcome.stderr!r}")
            return int(match[1])
        return int(outcome.stderr.strip()) * 1024
    if kind == "api":
        if not outcome.stderr.strip().isdigit():
            raise RuntimeError(f"invalid interval report {outcome.stderr!r}")
        return int(outcome.stderr) / 1e6
    if kind == "count":
        fields = outcome.stderr.split()
        if len(fields) != len(COUNTERS):
            raise RuntimeError(f"unexpected instrumentation report {outcome.stderr!r}")
        return dict(zip(COUNTERS, map(int, fields), strict=True))
    if kind == "valgrind":
        log = outcome.stderr.decode()
        print(log, end="", flush=True)
        return memcheck_report(log)
    return elapsed


def measure(work, executables, size, rounds):
    idle = size is None
    if not idle:
        seed(work, size)
    rows = {}
    for exe in executables:
        counts = execute(exe, "count", idle)
        rows[exe.name] = dict(counts, peak_rss_bytes=execute(exe, "rss", idle), samples_ms=[])
    for i in range(rounds):
        for exe in (reversed(executables) if i % 2 else executables):
            rows[exe.name]["samples_ms"].append(execute(exe, idle=idle))
    result = summarize(rows)
    result["size"] = size
    if not idle:
        api = {exe.name: dict(samples_ms=[]) for exe in executables}
        for i in range(rounds):
            for exe in (reversed(executables) if i % 2 else executables):
                api[exe.name]["samples_ms"].append(execute(exe, "api"))
        result["api"] = summarize(api)
    return result


def paired_estimate(pairs):
    """Bootstrap the median of per-round ratios, resampling entire pairs."""
    if len(pairs) < BOOTSTRAP["minimum_pairs"] or any(min(pair) <= 0 for pair in pairs):
        return None
    ratios = [vast / c for vast, c in pairs]
    generator = random.Random(BOOTSTRAP["seed"])
    n = BOOTSTRAP["resamples"]
    samples = sorted(median(generator.choices(ratios, k=len(ratios))) for _ in range(n))
    tail = round(n * (1 - BOOTSTRAP["confidence"]) / 2)
    return dict(median_ratio=median(ratios), interval=[samples[tail - 1], samples[n - tail - 1]])


def summarize(rows):
    for row in rows.values():
        samples = row["samples_ms"]
        row.update(min_ms=min(samples), median_ms=median(samples), max_ms=max(samples))
    a, b = rows["vast"], rows["c"]
    pairs = list(zip(a["samples_ms"], b["samples_ms"], strict=True))
    return dict(**rows, ratio=a["median_ms"] / b["median_ms"] if b["median_ms"] else None,
                median_delta_ms=median(vast - c for vast, c in pairs), paired=paired_estimate(pairs))


def ratio_text(result):
    return "n/a" if result["ratio"] is None else f"{result['ratio']:.2f}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/lake/release/vastitas")
    parser.add_argument("--sizes", type=int, nargs="+", default=SIZES)
    parser.add_argument("--rounds", type=int, default=16)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--valgrind", action="store_true")
    parser.add_argument("--evidence", type=Path, help="save fixture sources and emitted LLVM modules")
    args = parser.parse_args()
    if not 1 <= args.rounds <= 100 or not all(0 <= n <= 128 * 2**20 for n in args.sizes):
        parser.error("use 1 to 100 rounds and sizes between 0 and 128 MiB")
    compiler = args.compiler.resolve()
    records = {}
    report = dict(os=sys.platform, arch=platform.machine(), rounds=args.rounds,
                  configuration=configuration(compiler), sha256=records,
                  valgrind=args.valgrind, chunk_bytes=65536, modes={})
    print("mode bytes vast_ms c_ms ratio vast_MiB c_MiB vast_alloc c_alloc vast_copy_B c_copy_B")
    with tempfile.TemporaryDirectory(prefix="vastitas-file-io-") as tmp:
        work = Path(tmp)
        idle = build(compiler, work, "idle", records, args.evidence)
        startup = report["startup"] = measure(work, idle, None, args.rounds)
        print("idle -", *(f"{startup[name]['median_ms']:.3f}" for name in ("vast", "c")), flush=True)
        if args.valgrind:
            control = execute(idle[0], "valgrind", idle=True)
            report["memcheck"] = {"startup": control}
        for mode in ("whole", "copy"):
            executables = build(compiler, work, mode, records, args.evidence)
            rows = report["modes"][mode] = []
            if args.valgrind:
                results = report["memcheck"][mode] = []
                for n in (0, 131073):
                    seed(work, n)
                    sample = execute(executables[0], "valgrind")
                    results.append(dict(size=n, **sample))
                    check_footprint(mode, sample, control)
            for size in args.sizes:
                row = measure(work, executables, size, args.rounds)
                rows.append(row)
                a, b = row["vast"], row["c"]
                print(mode, size, f"{a['median_ms']:.3f} {b['median_ms']:.3f} {ratio_text(row)}",
                      f"{a['peak_rss_bytes']/2**20:.2f} {b['peak_rss_bytes']/2**20:.2f}",
                      a["allocations"], b["allocations"], a["copied_bytes"], b["copied_bytes"], flush=True)
                api = row["api"]
                print("api", mode, size, f"{api['vast']['median_ms']:.4f}", f"{api['c']['median_ms']:.4f}",
                      ratio_text(api), flush=True)
            if mode == "copy" and len({row["vast"]["allocated_bytes"] for row in rows}) != 1:
                raise RuntimeError("copy allocation budget depends on file length")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
