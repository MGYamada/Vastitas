"""Compare the v0.1.0 and Lake CLIs with their matching wire-10 kernels.

Records single-run observations, not bounds. wait4 reports the largest RSS
reported for an individual process, not the simultaneous process-tree sum.
Scratch size is sampled, so brief peaks may be missed. No host paths enter
the report.
"""
import argparse
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
import time
import threading
from pathlib import Path

from package_source import package_version

ROOT = Path(__file__).resolve().parents[1]
# The release tag, not the later pre-migration development snapshot.
PREVIOUS_VERSION, PREVIOUS_COMMIT = "0.1.0", "87e34b62eb4ce5bd6a2a78c785e6b9b69eda899c"
CASES = {
    "flat": ["tests/fixtures/llvm-cli/main.vast"],
    "manifest": ["--manifest-path", "tests/fixtures/llvm-cli/Vastitas.toml"],
}
# Programs that v0.1.0 checks and does not build. The checkout builds them.
ADDED = [["examples/book/geometry/pointed.vast"],
         ["--manifest-path", "examples/packages/geometry/indexed/Vastitas.toml"]]
# Checked sources without a main. A build must refuse them and keep its output file.
LIBRARIES = [["tests/fixtures/flat-v012/twice.vast"], ["--manifest-path", "monad/Vastitas.toml"]]
USAGE = [
    [], ["--help"], ["-h"], ["--version"], ["check", "-h"], ["build", "--help"],
    ["audit-lean", "-h"], ["audit-lean"], ["audit-lean", "x", "y"], ["unknown"],
    ["check"], ["build", "input"], ["check", "missing"], ["check", "x", "y"],
    ["check", "x", "--manifest-path", "m"], ["check", "--manifest-path", "m", "--lib", "x"],
    ["check", "x", "--mode=fast"], ["build", "x", "-o", "out", "--mode", "unknown"],
    ["check", "x", "--llvm-proof-input", "--llvm-preview"], ["check", "x", "--lib", "-o"],
    ["check", "x", "--expect-function-revision", "r", "--print-function-revision"],
    ["check", "x", "--native-cc", "cc"], ["check", "x", "--openblas-prefix", "p"],
    ["check", b"missing-\xff.vast"], ["check", "x", "--target-triple", b"x\xff", "--data-layout", "l",
                                 "--llvm-preview"],
]

# Compare the entire command synopsis, including the option lists for both
# input forms. Any additional edit to either side must still fail comparison.
SYNOPSIS_0_1_0 = b"""

Usage:
  vastitas check INPUT.vast [--lib LIBRARY.vast]...
  vastitas build INPUT.vast [--lib LIBRARY.vast]... -o OUTPUT
  vastitas check --manifest-path Vastitas.toml
  vastitas build --manifest-path Vastitas.toml -o OUTPUT [--openblas-prefix PREFIX] [--native-cc COMPILER]
  vastitas audit-lean LEAN4EXPORT.ndjson

"""
SYNOPSIS_0_1_1 = b"""

Usage:
  vastitas check INPUT.vast [--lib LIBRARY.vast]... [CHECK-OPTIONS]
  vastitas build INPUT.vast [--lib LIBRARY.vast]... -o OUTPUT [BUILD-OPTIONS]
  vastitas check --manifest-path Vastitas.toml [CHECK-OPTIONS]
  vastitas build --manifest-path Vastitas.toml -o OUTPUT [BUILD-OPTIONS]
  vastitas audit-lean LEAN4EXPORT.ndjson

CHECK-OPTIONS include --llvm-preview, --llvm-proof-input or --mode=fast|official, each with --target-triple TRIPLE --data-layout LAYOUT.
BUILD-OPTIONS include [--llvm-preview] [--mode=fast|official] [--openblas-prefix PREFIX] [--native-cc COMPILER].

"""
# `check --native` (#1184) came after v0.1.4.
SYNOPSIS_0_1_5 = SYNOPSIS_0_1_1.replace(
    b"--llvm-preview, --llvm-proof-input or --mode=fast|official, each with",
    b"--native, or one of --llvm-preview, --llvm-proof-input and --mode=fast|official with")
SYNOPSIS_0_1_7 = SYNOPSIS_0_1_5.replace(
    b"[--lib LIBRARY.vast]...", b"[--lib LIBRARY.vast]... [--dep NAME=PATH]...")
MANIFEST_HELP = b"Manifest mode accepts local path packages and cannot be mixed with INPUT.vast or --lib."
DEPENDENCY_HELP = (b"--dep adds a named dependency on a directory containing Vastitas.toml.\n"
                   b"Manifest mode accepts local path packages and cannot be mixed with INPUT.vast, --lib or --dep.")
PREVIEW_HELP = b"check --llvm-preview --target-triple TRIPLE --data-layout LAYOUT writes the modeled LLVM bytes."
NATIVE_HELP = (b"check --native also checks the LLVM module that build makes for this computer. "
               b"It links and installs nothing.\n")


def normalize(data, previous, current):
    banner = rb"^vastitas " + re.escape(previous.encode()) + rb"(?=(?: \(wire protocol 10\))?$)"
    data = re.sub(banner, b"vastitas " + current.encode(), data, flags=re.MULTILINE)
    # The host and parser migrations retain the v0.1.1 synopsis up to v0.1.4.
    # Only the listed versions share its reviewed changes from v0.1.0.
    if previous != "0.1.0" or current not in ("0.1.1", "0.1.2", "0.1.3", "0.1.4", "0.1.5", "0.1.6", "0.1.7", "0.1.8"):
        return data
    prefix = b"vastitas " + current.encode()
    synopsis = SYNOPSIS_0_1_5 if current in ("0.1.5", "0.1.6") else SYNOPSIS_0_1_1
    if current in ("0.1.7", "0.1.8"):
        synopsis = SYNOPSIS_0_1_7
        data = data.replace(MANIFEST_HELP, DEPENDENCY_HELP)
    data = re.sub(rb"^" + re.escape(prefix + SYNOPSIS_0_1_0), prefix + synopsis,
                  data, flags=re.MULTILINE)
    if current in ("0.1.5", "0.1.6", "0.1.7", "0.1.8"):
        data = data.replace(PREVIEW_HELP, NATIVE_HELP + PREVIEW_HELP)
    return data.replace(
        b"Build the backend first: lake -d lean-kernel build vastitas-kernel",
        b"Build from source: lake build").replace(
        b"compiler/linker for numerical builds", b"compiler/linker for native builds").replace(
        b"build --llvm-preview -o OUTPUT uses the native target and requires the llvm-native feature.",
        b"build uses LLVM for the native target. --llvm-preview is accepted for compatibility.").replace(
        b"build --llvm-preview --mode=fast|official", b"build --mode=fast|official")


def scratch_bytes(directory):
    size = 0
    for root, _, files in os.walk(directory):
        for name in files:
            try:
                size += os.lstat(os.path.join(root, name)).st_size
            except FileNotFoundError:
                pass
    return size


def measured(command, env, scratch, expected_code):
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        stop = threading.Event()
        peak = 0

        def sample():
            nonlocal peak
            while not stop.wait(0.005):
                peak = max(peak, scratch_bytes(scratch))

        sampler = threading.Thread(target=sample)
        start = time.monotonic_ns()
        with subprocess.Popen(command, cwd=ROOT, env=env, stdout=stdout, stderr=stderr) as child:
            sampler.start()
            try:
                _, status, usage = os.wait4(child.pid, 0)
                elapsed = time.monotonic_ns() - start
                child.returncode = os.waitstatus_to_exitcode(status)
            finally:
                stop.set()
                sampler.join()
            stdout.seek(0)
            stderr.seek(0)
            output = (child.returncode, stdout.read(), stderr.read())
            if child.returncode != expected_code:
                raise RuntimeError(f"invocation failed: {command!r}: {output!r}")
            return output, {"wall_ns": elapsed,
                            "max_rss_bytes": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
                            "sampled_scratch_bytes": peak}


def compare(previous, current, previous_commit, current_commit):
    if previous_commit != PREVIOUS_COMMIT or not re.fullmatch(r"[0-9a-f]{40}", current_commit):
        raise ValueError("expected the pinned release commit and a full candidate commit ID")
    version = package_version(ROOT)
    env = {k: v for k, v in os.environ.items() if not k.startswith("VASTITAS_")}
    env["LEAN_NUM_THREADS"] = "1"
    for args in USAGE:
        old, new = (subprocess.run([exe, *args], cwd=ROOT, env=env, capture_output=True, timeout=30)
                    for exe in (previous, current))
        if (old.returncode, normalize(old.stdout, PREVIOUS_VERSION, version),
                normalize(old.stderr, PREVIOUS_VERSION, version)) != (new.returncode, new.stdout, new.stderr):
            raise ValueError(f"CLI status or output changed for {args!r}")
    versions = {label: subprocess.check_output([exe, "--version"], env=env, text=True, timeout=30).strip()
                for label, exe in (("previous", previous), ("current", current))}
    if versions != {"previous": f"vastitas {PREVIOUS_VERSION} (wire protocol 10)",
                    "current": f"vastitas {version} (wire protocol 10)"}:
        raise ValueError(f"unexpected CLI versions: {versions}")
    report = {"os": platform.system(), "arch": platform.machine(), "cli_cases": len(USAGE),
              "commits": {"previous": previous_commit, "current": current_commit},
              "versions": versions, "inputs": CASES, "lean_threads": 1, "cases": {}}
    with tempfile.TemporaryDirectory(prefix="vastitas cli ") as temp:
        work = Path(temp)
        scratch = work / "tmp"
        scratch.mkdir()
        env["TMPDIR"] = str(scratch)
        output = work / "program"
        for name, inputs in CASES.items():
            records = report["cases"][name] = {}
            expected = {}
            for label, exe in (("previous", previous), ("current", current)):
                records[label] = {"cli_bytes": exe.stat().st_size}
                for phase, command in [("check", [exe, "check", *inputs]),
                                       ("build", [exe, "build", *inputs, "-o", output]),
                                       ("run", [output])]:
                    result, record = measured(command, env, scratch, 42 if phase == "run" else 0)
                    if result != expected.setdefault(phase, result):
                        raise ValueError(f"{name} {phase} changed status or output")
                    records[label][phase] = record
                records[label]["program_bytes"] = output.stat().st_size
                output.unlink()
        for inputs in ADDED:
            for command in ([current, "check", *inputs], [current, "build", *inputs, "-o", output], [output]):
                subprocess.run(command, cwd=ROOT, env=env, capture_output=True, check=True, timeout=60)
            output.unlink()
        for inputs in LIBRARIES:
            subprocess.run([current, "check", *inputs], cwd=ROOT, env=env, capture_output=True,
                           check=True, timeout=60)
            output.write_bytes(b"preserve")
            rejected = subprocess.run([current, "build", *inputs, "-o", output], cwd=ROOT,
                                      env=env, capture_output=True, timeout=60)
            if (rejected.returncode != 1 or rejected.stdout or b"E_MAIN:" not in rejected.stderr
                    or output.read_bytes() != b"preserve"):
                raise ValueError(f"the build of a library was not rejected safely: {inputs!r}")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", action="version", version=PREVIOUS_COMMIT,
                        help="print the commit to check out for the previous CLI")
    parser.add_argument("--previous-commit", required=True)
    parser.add_argument("--current-commit", required=True)
    parser.add_argument("previous", type=Path)
    parser.add_argument("current", type=Path)
    options = parser.parse_args()
    print(json.dumps(compare(options.previous.resolve(), options.current.resolve(),
                             options.previous_commit, options.current_commit), indent=2))
