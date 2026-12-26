#!/usr/bin/env python3
"""Time the loops of Vastitas programs against C (#411).

Each workload is one closed program with a loop. `vastitas build` makes the
Vastitas arm. `LoopControls.c` gives two C programs of the same computation:

- `exact_c` uses the unbounded integers of the Lean runtime, as the Vastitas
  program does. It is the equivalent C program, and the bulk budget of
  `config/performance-budgets.toml` judges the ratio to it.
- `machine_c` uses 64-bit integers, which hold the values of these workloads
  only. Its ratio is a reference for the cost of unbounded integers and has no
  budget.

Every program compares its result with the expected integer and exits with 0
only when both agree. The three arms run once in each round, in rotating
order, and one run times the whole process. The record keeps every time, the
runtime calls of the LLVM module and the peak resident bytes of each arm, which
one more run of each program gives under a small launcher.
"""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time

from harness import (LEAN_COMMIT, LLVM_VERSION, PAIRS, PEAK_MEMORY, ROOT, WARMUP_PAIRS, capture, cpu_name, digest,
                     host_key, linux_runtime_libraries, peak_bytes, peak_launcher, runtime_call_sites)
import verdict

CONTROLS = "experiments/compiler_validation/performance/LoopControls.c"
SOURCES = ("experiments/compiler_validation/performance/loops.py", CONTROLS, PEAK_MEMORY,
           "config/performance-budgets.toml")
PROGRAMS = ("vastitas", "exact_c", "machine_c")


def sum_of_squares(n):
    return n * (n + 1) * (2 * n + 1) // 6


def primes_below(n):
    return sum(all(k % d for d in range(2, int(k ** 0.5) + 1)) for k in range(2, n))


def orbit(n):
    a, b = 1, 0
    for _ in range(n):
        a, b = (2 * a + b) % 64, (a + b) % 64
    return a * 64 + b


@dataclass(frozen=True)
class Loop:
    case: int
    n: int
    expected: object
    source: str


LOOPS = {
    "sum-of-squares": Loop(0, 300_000, sum_of_squares, """
fn compute(n: Int) -> Int {
    let mut sum = 0;
    for k in 1..=n { sum = sum + k * k; }
    sum
}
"""),
    "primes": Loop(1, 8_000, primes_below, """
fn smallest_divisor(n: Nat) -> Nat {
    let mut d: Nat = 2;
    loop {
        if d >= n { break n; }
        if n / d * d == n { break d; }
        d = d + 1;
    }
}
fn compute(n: Nat) -> Nat {
    let mut count: Nat = 0;
    for k in 2..n {
        if smallest_divisor(k) == k { count = count + 1; }
    }
    count
}
"""),
    "orbit": Loop(2, 1_000_000, orbit, """
fn reduce(x: Int) -> Int { x - x / 64 * 64 }
fn compute(n: Nat) -> Int {
    let mut p = pair(1, 0);
    for _ in 0..n {
        let a = pair_first(p);
        let b = pair_second(p);
        p = pair(reduce(2 * a + b), reduce(a + b));
    }
    pair_first(p) * 64 + pair_second(p)
}
"""),
}


def program(load):
    return f"{load.source.lstrip()}fn main() -> Int {{ if compute({load.n}) == {load.expected(load.n)} {{ 0 }} else {{ 1 }} }}\n"


def build(name, work, args, environment):
    """Build the three programs and the launcher that reports their memory. The last result
    has the runtime calls of the LLVM module."""
    load = LOOPS[name]
    source = work / "loop.vast"
    source.write_text(program(load))
    programs = {arm: work / arm for arm in PROGRAMS}
    run = lambda *command: subprocess.run(command, cwd=work, env=environment, check=True, stdout=subprocess.DEVNULL)
    run(args.frontend, "build", source, "-o", programs["vastitas"])
    triple, layout = (line.split("=", 1)[1] for line in capture([args.backend, "describe"]).splitlines()
                      if line.split("=", 1)[0] in ("triple", "layout"))
    module = json.loads(capture([args.frontend, "check", source, "--llvm-proof-input",
                                 "--target-triple", triple, "--data-layout", layout]))["llvm"]
    if module["kind"] != "program" or module["loops"] is not True:
        raise ValueError(f"expected a program with a loop, not {module['kind']}")
    sdk = ["-isysroot", environment["SDKROOT"]] if sys.platform == "darwin" else []
    libraries = ([f"-L{linux_runtime_libraries(args.lean_prefix, work)}", "-lm", "-lpthread"]
                 if sys.platform.startswith("linux") else [])
    for exact, arm in ((1, "exact_c"), (0, "machine_c")):
        flags = ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", f"-DEXACT={exact}", f"-DCASE={load.case}",
                 f"-DN={load.n}", f'-DEXPECTED="{load.expected(load.n)}"']
        if exact:
            run(args.clang, *sdk, *flags, "-isystem", args.lean_prefix / "include", "-c", ROOT / CONTROLS,
                "-o", work / "exact.o")
            run(args.lean_prefix / "bin/leanc", *sdk, work / "exact.o", *libraries, "-o", programs[arm])
        else:
            run(args.clang, *sdk, *flags, ROOT / CONTROLS, "-o", programs[arm])
    return programs, peak_launcher(args.clang, sdk, work), runtime_call_sites(module["ir"])


def timed(path):
    """Wall nanoseconds of one run, which must confirm its own result."""
    start = time.perf_counter_ns()
    process = subprocess.Popen([path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    _, status = os.waitpid(process.pid, 0)
    elapsed = time.perf_counter_ns() - start
    process.returncode = os.waitstatus_to_exitcode(status)
    if process.returncode != 0:
        raise ValueError(f"{path.name} failed its exact check")
    return elapsed


def sample(programs, rounds, warmup):
    """Run every program once in each round, in rotating order, and drop the warm-up rounds."""
    rows = []
    for index in range(-warmup, rounds):
        order = [PROGRAMS[(index + shift) % len(PROGRAMS)] for shift in range(len(PROGRAMS))]
        row = {arm: timed(programs[arm]) for arm in order}
        if index >= 0:
            rows.append(row)
    return rows


def judge(rows, budgets):
    """The budgeted ratio to the equivalent C program and the reference ratio to machine integers."""
    pairs = [(row["vastitas"] / 1e9, row["exact_c"] / 1e9) for row in rows]
    reference, interval = verdict.median_interval([row["vastitas"] / row["machine_c"] for row in rows], budgets)
    return {**verdict.bulk_verdict(pairs, budgets, 1),
            "reference": {"arm": "machine_c", "median_ratio": reference, "interval": interval}}


def measure(name, args, budgets, environment):
    load = LOOPS[name]
    with tempfile.TemporaryDirectory(prefix=f"vastitas-loop-{name}-") as directory:
        programs, launcher, calls = build(name, Path(directory), args, environment)
        rows = sample(programs, 1 if args.smoke else PAIRS, 0 if args.smoke else WARMUP_PAIRS)
        peak = {arm: peak_bytes(launcher, [programs[arm]]) for arm in PROGRAMS}
    return {"iterations": load.n, "expected": str(load.expected(load.n)), "runtime_call_sites": calls,
            "peak_rss_bytes": peak, "elapsed_ns": rows,
            **({} if args.smoke else {"judged": judge(rows, budgets)})}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for flag in ("frontend", "backend", "clang", "lean-prefix"):
        parser.add_argument("--" + flag, required=True, type=lambda path: Path(path).resolve(strict=True))
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--smoke", action="store_true", help="run each program once and judge nothing; any Clang")
    args = parser.parse_args()
    budgets = verdict.load()
    clang = capture([args.clang, "--version"]).splitlines()[0]
    if not args.smoke and f"clang version {LLVM_VERSION} " not in clang + " ":
        raise SystemExit(f"timing needs Clang {LLVM_VERSION}, the version of the LLVM object generation")
    if LEAN_COMMIT not in capture([args.lean_prefix / "bin/lean", "--version"]):
        raise SystemExit("the Lean toolchain differs from the pin")
    environment = dict(os.environ)
    if sys.platform == "darwin":
        environment["SDKROOT"] = capture(["xcrun", "--show-sdk-path"])
    else:
        environment["LEAN_CC"] = "cc"
    record = {
        "schema": 1, "issue": 411, "smoke": args.smoke, "clang": clang,
        "host": {"key": host_key(), "system": platform.system(), "machine": platform.machine(), "cpu": cpu_name()},
        "sources": {source: digest(ROOT / source) for source in SOURCES},
        "loops": {name: measure(name, args, budgets, environment) for name in LOOPS},
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
    for name, loop in record["loops"].items():
        if judged := loop.get("judged"):
            low, high = judged["interval"]
            print(f"{name}: {judged['median_ratio']:.2f} [{low:.2f}, {high:.2f}] of exact C: {judged['verdict']}; "
                  f"{judged['reference']['median_ratio']:.1f} of machine C")
        else:
            print(f"{name}: every program gave the expected result")


if __name__ == "__main__":
    main()
