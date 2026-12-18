#!/usr/bin/env python3
"""Exercise the public decimal reader under a single wall-clock budget (#1126)."""

import argparse
from pathlib import Path
import subprocess
import tempfile
import time


CLI = Path(__file__).resolve().parents[1] / "target/lake/release/vastitas"
SIZES = (50_000, 100_000, 200_000, 400_000, 1_000_000)
SECONDS = 30


def check(cli):
    with tempfile.TemporaryDirectory(prefix="vastitas-decimal-") as directory:
        source = Path(directory) / "large.vast"
        deadline = time.monotonic() + SECONDS
        for size in SIZES:
            number = "9" * size
            source.write_text(f"fn main() -> Int {{ {number} - {number} + 42 }}\n", encoding="ascii")
            start = time.monotonic()
            try:
                result = subprocess.run([cli, "check", source], capture_output=True, timeout=deadline - start)
            except subprocess.TimeoutExpired as error:
                raise SystemExit(f"{size} digits: exceeded {SECONDS}s total decimal check budget") from error
            if result.returncode or result.stderr or result.stdout != f"checked {source}\n".encode():
                raise SystemExit(f"{size} digits: check failed ({result.returncode}): {result.stderr[:500]!r}")
            print(f"{size} digits per literal, {source.stat().st_size} bytes, {time.monotonic() - start:.3f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=CLI)
    check(parser.parse_args().cli.resolve())
