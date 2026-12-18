#!/usr/bin/env python3
"""Public dynamic-shape refusals, static LLVM controls and standalone arena checks."""
import argparse
import datetime as dt
import importlib.util
import json
import os
from pathlib import Path
import platform
import shutil
import re
import sys

from cases import HERE, ROOT, shapes, static_source, write_package

# Reuse only bounded command logging/capture/hash utilities. No tensor fixture,
# transformation, arithmetic or timing result is reused.
_spec = importlib.util.spec_from_file_location("tree_runner", ROOT / "experiments/contraction_trees/run.py")
_module = importlib.util.module_from_spec(_spec)
sys.path.insert(0, str(ROOT / "experiments/contraction_trees"))
# The imported module names cases; supply its own module during import.
_saved = sys.modules.pop("cases")
try:
    _spec.loader.exec_module(_module)
finally:
    sys.modules["cases"] = _saved
    sys.path.pop(0)
Runner, dump, sha, capture_wire, verify_inputs = (_module.Runner, _module.dump, _module.sha, _module.capture_wire, _module.verify_inputs)
FLAGS = ["-std=c11", "-O3", "-fno-lto", "-Wall", "-Wextra", "-Werror"]


_spec = importlib.util.spec_from_file_location("llvm_measurement", ROOT / "experiments/llvm_measurement.py")
measurement = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(measurement)


def profile(path, scalar, transpose):
    (path / "profile.h").write_text(f"#define SCALAR {scalar}\n#define TRANSPOSE {transpose}\n")


def instrument_gemm(path):
    path.write_text('#include "calls.h"\n#define cblas_dgemm shape_dgemm\n#define cblas_zgemm shape_zgemm\n' + (ROOT / "lean-kernel/numerical/gemm.c").read_text())


def native(runner, path, scalar, transpose, prefix, cc, sanitize, no_lsan):
    path.mkdir(parents=True)
    profile(path, scalar, transpose)
    instrument_gemm(path / "gemm.c")
    flags = FLAGS if not sanitize else ["-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    if sanitize and sys.platform.startswith("linux"):
        flags += ["-fno-pie", "-no-pie"]
    exe = path / "native"
    runner.run([cc, *flags, "-DBENCH_STANDALONE", "-I", path, "-I", HERE, "-I", ROOT / "lean-kernel/numerical", "-I", prefix / "include", "-I", ROOT / "lean-kernel/native", HERE / "probe.c", ROOT / "lean-kernel/native/diagonal.c", path / "gemm.c", prefix / "lib/libopenblas.a", "-lm", "-lpthread", "-o", exe], phase="native_compile")
    env = dict(runner.env)
    if no_lsan:
        env["ASAN_OPTIONS"] = env.get("ASAN_OPTIONS", "") + ":detect_leaks=0"
    result = runner.run([exe], env=env, phase="sanitizer" if sanitize else "native_validation")
    rows = [json.loads(line) for line in result["stdout"].splitlines()]
    if len(rows) != 12:
        raise ValueError("missing native rows")
    return dict(scalar=scalar, transpose=transpose, sanitizer=sanitize, rows=rows)


def check_dynamic(runner, args, work, scalar, transpose, twice, target):
    package = work / ("two-calls" if twice else "one-call")
    write_package(package, scalar, transpose, twice=twice)
    wire = capture_wire(runner, args.frontend, package)
    inputs = ["--manifest-path", package / "Vastitas.toml"]
    runner.run([args.frontend, "check", *inputs], phase="public_check")
    result = runner.run([args.kernel, "llvm-build", *target], input=wire, required=False,
                        phase="independent_dynamic_refusal")
    response = json.loads(result["stdout"])
    dump(package / "response.json", response)
    if (result["returncode"] != 1 or response["version"] != _module.PROTOCOL
            or response["ok"] is not False or "llvm" in response
            or response["diagnostics"][0]["code"] != "E_UNSUPPORTED"):
        raise ValueError("unexpected dynamic shape translation result")
    previous = package / "program"
    previous.write_bytes(b"previous")
    result = runner.run([args.frontend, "build", *inputs, "--openblas-prefix", args.prefix,
                         "--native-cc", args.cc, "-o", previous],
                        required=False, phase="public_dynamic_refusal")
    first = re.search(r"\bE_[A-Z0-9_]+:", result["stderr"])
    if (result["returncode"] != 1 or result["stdout"] or not first
            or first[0] != "E_UNSUPPORTED:" or previous.read_bytes() != b"previous"):
        raise ValueError("dynamic shape build changed the executable or the diagnostic")


def check_static(runner, args, work, scalar, transpose, shape):
    name, m, k, n, pad = shape
    package = work / name
    write_package(package, scalar, transpose)
    (package / "src/main.vast").write_text(static_source(scalar, transpose, m, k, n, pad))
    wire = capture_wire(runner, args.frontend, package)
    ir = measurement.checked_build(runner, package, package, args.frontend, args.kernel,
                                   args.prefix, args.cc, wire, _module.PROTOCOL)
    if ir.count("call i32 @vq_storage_gemm(") != 2 or ir.count("call i32 @vq_storage_expect(") != m * n:
        raise ValueError("fixed-layout control lost a GEMM or result check")
    return measurement.target_header(ir)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--frontend", type=Path, default=ROOT / "target/lake/release/vastitas")
    parser.add_argument("--kernel", type=Path, default=ROOT / "lean-kernel/.lake/build/bin/vastitas-kernel")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--no-leak-sanitizer", action="store_true")
    args = parser.parse_args()
    if sys.platform == "darwin" and not args.no_leak_sanitizer:
        parser.error("Apple ASan lacks LSan; pass --no-leak-sanitizer explicitly")
    for name in ("prefix", "output", "frontend", "kernel"):
        setattr(args, name, getattr(args, name).resolve())
    args.output.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", GOTO_NUM_THREADS="1", VASTITAS_KERNEL=str(args.kernel), VASTITAS_KERNEL_ROOT=str(ROOT / "lean-kernel"))
    runner = Runner(args.output, env)
    info = dict(started=dt.datetime.now(dt.timezone.utc).isoformat(), argv=sys.argv, platform=platform.platform(),
                performance="not measured; instrumented correctness/cost only", source_sha256={},
                lsan="explicitly unavailable" if args.no_leak_sanitizer else "enabled", commands={})
    for name, command in {"git":["git","rev-parse","HEAD"],"dirty":["git","status","--short"],"lean":["lean","--version"],"cc":[args.cc,"--version"]}.items():
        info["commands"][name] = runner.run(command, phase="environment")
    for rel in ("experiments/llvm_measurement.py", "llvm/runtime", "experiments/runtime_shapes", "experiments/native_cleanup.py", "experiments/contraction_trees/run.py", "experiments/contraction_trees/cases.py", "experiments/storage_copy/run.py", "lean-kernel/native", "lean-kernel/numerical", "src/storage.rs", "src/frontend/resource_parser.rs", "src/frontend/numerical_representation.rs", "lean-kernel/VastitasKernel/ResourceSource.lean", "lean-kernel/VastitasKernel/ResourceCodegen.lean", "lean-kernel/VastitasKernel/StorageCodegen.lean", "lean-kernel/VastitasKernel/ResourceProtocol.lean", "lean-kernel/VastitasKernel/StorageFunctions.lean", "lean-kernel/VastitasKernel/StorageFunctionSyntax.lean", "lean-kernel/VastitasKernel/StorageFunctionReceipts.lean", "lean-kernel/VastitasKernel/StorageFunctionContext.lean", "lean-kernel/VastitasKernel/StorageFunctionOperations.lean", "lean-kernel/VastitasKernel/StorageFunctionNumerical.lean", "lean-kernel/VastitasKernel/StorageFunctionCalls.lean", "lean-kernel/VastitasKernel/StorageFunctionExpansion.lean", "lean-kernel/VastitasKernel/StorageFunctionChecks.lean"):
        path = ROOT / rel
        files = [path] if path.is_file() else path.rglob("*")
        for f in files:
            if f.is_file() and not any(p in f.parts for p in (".lake", "__pycache__", "results")):
                key = str(f.relative_to(ROOT)); info["source_sha256"][key] = sha(f)
                target = args.output / "source" / key; target.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(f, target)
    for f in (ROOT / "lean-kernel/VastitasKernel").glob("StorageShape*.lean"):
        key = str(f.relative_to(ROOT)); info["source_sha256"][key] = sha(f)
        target = args.output / "source" / key; target.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(f, target)
    for f in (args.frontend,args.kernel,args.prefix / "lib/libopenblas.a",args.prefix / "include/cblas.h",args.prefix / "include/openblas_config.h"):
        info["source_sha256"][str(f)] = sha(f)
    dump(args.output / "environment.json", info)
    records, validation = [], []
    try:
        for scalar in (0,1):
            for transpose in (0,1):
                name = f"{'complex' if scalar else 'real'}-{'transpose' if transpose else 'normal'}"
                work = args.output / name; work.mkdir()
                for sanitize in (False,True):
                    validation.append(native(runner,work / ("sanitized" if sanitize else "native-test"),scalar,transpose,args.prefix,args.cc,sanitize,args.no_leak_sanitizer))
                    dump(args.output / "native-validation.json",validation)
                for shape in shapes():
                    target = check_static(runner, args, work, scalar, transpose, shape)
                    records.append(dict(profile=name, shape=shape, result="static-llvm"))
                for twice in (False, True):
                    check_dynamic(runner, args, work, scalar, transpose, twice, target)
                    records.append(dict(profile=name, calls=1 + int(twice), result="E_UNSUPPORTED"))
                dump(args.output / "records.json", records)
                print(f"{name}: {len(shapes())} static LLVM controls, two dynamic refusals and C probes passed",
                      flush=True)
        verify_inputs(info["source_sha256"])
        info["inputs_unchanged"] = True
        dump(args.output / "status.json", dict(schema="llvm-static-controls-v1", status="passed",
             records=len(records), native=len(validation), performance="not measured"))
    except Exception as error:
        dump(args.output / "status.json",dict(status="failed",reason=str(error),performance="not measured"));raise
    finally:
        dump(args.output / "commands.json", runner.commands)
        info["finished"]=dt.datetime.now(dt.timezone.utc).isoformat();dump(args.output / "environment.json",info)


if __name__ == "__main__":
    main()
