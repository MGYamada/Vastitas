#!/usr/bin/env python3
"""Check single and vector Int and I64 reads and time a native I64 program against C.

The timed inputs are complete ASCII records on regular files. Both programs
include startup, parsing, owned vector construction, the trailing token and
one output line. No thresholds or cross-host performance claims.
"""
import argparse
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

from native_programs import runtime_ir, runtime_object

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests/fixtures/stdio-input"


def item(i, wide=False):
    if i % 8192 < 2:
        value = -(2 ** 63) if i % 8192 == 0 else 2 ** 63 - 1
        return value ** 3 if wide else value
    return (i * 104729) % 2000003 - 1000001


def records(path, n, wide=False):
    with path.open("wb") as file:
        file.write(f"{n}\n".encode())
        for start in range(0, n, 4096):
            file.write((" ".join(str(item(i, wide)) for i in range(start, min(start + 4096, n))) + "\n").encode())
        file.write(b"END\n")
    return f"{n} {item(0, wide) if n else 0} {item(n-1, wide) if n else 0} END\n".encode()


def check(command, path, expected, memory=False):
    if memory:
        flags = ["-l"] if sys.platform == "darwin" else ["-f", "%M"]
        command = ["/usr/bin/time", *flags, *command]
    with path.open("rb") as file:
        start = perf_counter_ns()
        run = subprocess.run(command, stdin=file, capture_output=True, timeout=60,
                             env={**os.environ, "LC_ALL": "C"})
        elapsed = (perf_counter_ns() - start) / 1e6
    if run.returncode or run.stdout != expected or (run.stderr and not memory):
        raise RuntimeError(f"{command} returned {run.returncode}: {run.stdout!r}, {run.stderr!r}")
    if not memory:
        return elapsed
    if sys.platform == "darwin":
        match = re.search(rb"(\d+)\s+maximum resident set size", run.stderr)
        if not match:
            raise RuntimeError(f"missing RSS report: {run.stderr!r}")
        return int(match[1]) / 1024 ** 2
    return int(run.stderr) / 1024


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/lake/release/vastitas")
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--sizes", type=int, nargs="+", default=[0, 1, 1000, 10000, 100000, 1000000])
    args = parser.parse_args()
    if args.rounds < 1 or any(n < 0 or n > 1000000 for n in args.sizes):
        parser.error("use positive rounds and sizes between 0 and 1000000")
    with tempfile.TemporaryDirectory(prefix="vastitas-stdio-") as directory:
        work = Path(directory)
        native, baseline, verify = [work / name for name in ["native", "baseline", "verify"]]
        exact = runtime_object(work, "verify-runtime", runtime_ir(work, "exact", "stdio"))
        source = [FIXTURE / "batch.vast", "--dep", f"monad={ROOT / 'monad'}"]
        for cmd in ([args.compiler, "check", *source],
                    [args.compiler, "build", *source, "-o", native],
                    [os.environ.get("CC", "cc"), "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                     FIXTURE / "baseline.c", "-o", baseline],
                    ["leanc", "-O2", FIXTURE / "verify.c", exact, "-o", verify]):
            subprocess.run(cmd, check=True, timeout=180, stdout=subprocess.DEVNULL)
        data = work / "input"
        print(f"median of {args.rounds} alternating runs, peak RSS in a separate run")
        print("n bytes vast_ms c_ms ratio vast_MiB c_MiB")
        for n in args.sizes:
            # The unbounded corpus contains both signs of >128-bit values.
            # Only the I64 corpus goes into the timed comparison.
            records(data, n, wide=True)
            for mode in ["single", "vector"]:
                check([verify, mode, "Int"], data, b"")
            expected = records(data, n)
            for mode in ["single", "vector"]:
                check([verify, mode, "I64"], data, b"")
            samples = {native: [], baseline: []}
            rss = {exe: check([exe], data, expected, True) for exe in samples}
            for i in range(args.rounds):
                for exe in (reversed(samples) if i % 2 else samples):
                    samples[exe].append(check([exe], data, expected))
            a, b = (median(sample) for sample in samples.values())
            print(f"{n} {data.stat().st_size} {a:.3f} {b:.3f} {a / b:.2f} "
                  f"{rss[native]:.2f} {rss[baseline]:.2f}", flush=True)


if __name__ == "__main__":
    main()
