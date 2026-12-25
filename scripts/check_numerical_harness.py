#!/usr/bin/env python3
"""Check LLVM support for numerical experiment fixtures.

This is a correctness regression for #880, not a timing or release gate. The
fixtures currently use F64<RR> and F64<CC>; binary32 admission is separate.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import tempfile

from check_resource_cleanup import Runner, capture_wire
from kernel_protocol import CURRENT_PROTOCOL

ROOT = Path(__file__).resolve().parents[1]
FAMILIES = ('public_gemm', 'tensor_packing', 'contraction_trees', 'runtime_shapes')


def fixtures(name):
    spec = importlib.util.spec_from_file_location(
        'entry_' + name, ROOT / 'experiments' / name / 'cases.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_case(runner, frontend, kernel, family, package, prefix, cc):
    manifest = package / "Vastitas.toml"
    wire = capture_wire(runner, frontend, package)
    runner.run([frontend, "check", "--manifest-path", manifest])
    result = runner.run([kernel, "llvm-build", "aarch64-apple-darwin", "e-m:o-i64:64-n32:64-S128"],
                        input=wire, required=False)
    response = json.loads(result["stdout"])
    if response.get("version") != CURRENT_PROTOCOL or "lean_source" in response:
        raise ValueError("unexpected kernel response")
    executable = package / "program"
    command = [frontend, "build", "--manifest-path", manifest, "-o", executable]
    if prefix is not None:
        command += ["--openblas-prefix", prefix]
    if cc is not None:
        command += ["--native-cc", cc]
    if family == "runtime_shapes":
        if (response.get("ok") is not False or result["returncode"] != 1
                or response["diagnostics"][0]["code"] != "E_UNSUPPORTED" or "llvm" in response):
            raise ValueError("expected LLVM to refuse dynamic shapes")
        executable.write_bytes(b"previous")
        built = runner.run(command, required=False)
        if (built["returncode"] != 1 or "E_UNSUPPORTED:" not in built["stderr"]
                or built["stdout"] or executable.read_bytes() != b"previous"):
            raise ValueError("runtime-shape failure changed the output or diagnostic")
        return False
    llvm = response.get("llvm", {})
    if (result["returncode"] or response.get("ok") is not True or llvm.get("kind") != "program"
            or llvm.get("runtime") != ["storage", "gemm"]
            or not llvm.get("ir") or llvm.get("verification_endpoint") != "modeled-llvm-bytes"):
        raise ValueError("expected a checked LLVM GEMM program")
    if prefix is None:
        return False
    runner.run(command)
    output = runner.run([executable])
    if output["stdout"] or output["stderr"]:
        raise ValueError("unexpected numerical program output")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frontend', type=Path, default=ROOT / 'target/lake/release/vastitas')
    parser.add_argument('--prefix', type=Path,
                        help='build supported fixtures with pinned OpenBLAS 0.3.34')
    parser.add_argument('--cc', help='optional numerical native compiler executable')
    args = parser.parse_args()
    if args.cc is not None and args.prefix is None:
        parser.error('--cc requires --prefix')
    frontend = args.frontend.resolve()
    kernel = ROOT / 'lean-kernel/.lake/build/bin/vastitas-kernel'
    prefix = args.prefix.resolve() if args.prefix is not None else None
    if not frontend.is_file() or not kernel.is_file():
        parser.error('run lake build first')
    runner = Runner(dict(os.environ, VASTITAS_KERNEL=str(kernel),
                         VASTITAS_KERNEL_ROOT=str(ROOT / 'lean-kernel'),
                         OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', GOTO_NUM_THREADS='1'))
    total = executed = 0
    with tempfile.TemporaryDirectory(prefix='vastitas-harness-entry-') as directory:
        for family in FAMILIES:
            module = fixtures(family)
            cases = ([(scalar, transpose) for scalar in (0, 1) for transpose in (0, 1)]
                     if family == 'runtime_shapes' else module.cases(smoke=True))
            for index, case in enumerate(cases):
                package = Path(directory) / family / str(index)
                if family == 'runtime_shapes':
                    module.write_package(package, *case)
                else:
                    module.write_package(case, package)
                executed += check_case(runner, frontend, kernel, family, package, prefix, args.cc)
                total += 1
            print(f"{family}: {len(cases)} LLVM outcomes checked", flush=True)
    print(f"{total} fixtures checked, {executed} executables run")


if __name__ == '__main__':
    main()
