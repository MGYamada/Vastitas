#!/usr/bin/env python3
"""Compare frontend work in two LLVM-enabled hosts built from the same tree."""

import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time


def source(size):
    # Stop at the same syntax error after lexing the entire buffer. Keep the
    # number of declarations and the diagnostic size independent of the file.
    line = b"// input for the lexer\n"
    suffix = b"fn main() -> Int { 40 + }\n"
    rows, padding = divmod(size - len(suffix), len(line))
    return line * rows + b" " * padding + suffix


def compare(dev, release):
    if dev.samefile(release):
        raise ValueError("two different host builds are required")
    records = []
    with tempfile.TemporaryDirectory(prefix="vastitas-profiles-") as directory:
        path = Path(directory) / "incomplete.vast"
        env = dict(os.environ, VASTITAS_KERNEL=str(path.parent / "must-not-start"))
        for size in (250_000, 1_000_000, 4_000_000):
            path.write_bytes(source(size))
            samples = {"dev": [], "release": []}
            expected = None
            for trial in range(4):
                order = [("dev", dev), ("release", release)]
                for label, cli in order if trial % 2 == 0 else reversed(order):
                    start = time.monotonic_ns()
                    run = subprocess.run([cli, "check", path], env=env, capture_output=True, timeout=30)
                    elapsed = time.monotonic_ns() - start
                    if run.returncode != 1 or run.stdout or b"E_PARSE:" not in run.stderr:
                        raise ValueError(f"{label}: expected a parse error at {size} bytes, got {run}")
                    if expected is not None and expected != run.stderr:
                        raise ValueError(f"different diagnostics at {size} bytes")
                    expected = run.stderr
                    if trial:
                        samples[label].append(elapsed)
            records.append({"bytes": size, "wall_ns": samples,
                            "median_ns": {k: statistics.median(v) for k, v in samples.items()}})
    return {"os": platform.system(), "arch": platform.machine(), "samples": records}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dev", type=Path)
    parser.add_argument("release", type=Path)
    options = parser.parse_args()
    print(json.dumps(compare(options.dev.resolve(), options.release.resolve()), indent=2))
