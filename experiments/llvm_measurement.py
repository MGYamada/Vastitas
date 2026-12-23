"""Replay public storage modules and insert measurement loops in private LLVM copies."""

import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PROFILES = {
    "public_gemm": (3, ("gemm",), 0),
    "tensor_packing": (4, ("pack3", "gemm"), 0),
    "contraction_trees": (6, ("pack3", "gemm", "regroup3", "gemm"), 3),
}


def checked_build(runner, work, package, frontend, kernel, prefix, cc, wire, protocol, *, expect_failure=False):
    """Copy the exact public handoff at link time. Forward all arguments unchanged."""
    env = dict(runner.env, VASTITAS_KERNEL=str(kernel), VASTITAS_KERNEL_ROOT=str(ROOT / "lean-kernel"))
    manifest = package / "Vastitas.toml"
    cli = ["--manifest-path", manifest]
    runner.run([frontend, "check", *cli], env=env, phase="public_check_total")
    module = work / "program.ll"
    wrapper = work / "capture-link"
    wrapper.write_text(f"""#!{sys.executable}
import os, shutil, sys
from pathlib import Path
obj, = [Path(arg) for arg in sys.argv[1:] if Path(arg).name == "program.o"]
shutil.copyfile(obj.with_suffix(".ll"), {str(module)!r})
os.execvp({cc!r}, [{cc!r}, *sys.argv[1:]])
""")
    wrapper.chmod(0o755)
    exe = work / "canonical-program"
    runner.run([frontend, "build", *cli, "--openblas-prefix", prefix, "--native-cc", wrapper,
                "-o", exe], env=env, phase="public_build_total")
    result = runner.run([exe], phase="canonical_execution_validation", required=not expect_failure)
    check_execution(result, expect_failure)
    ir = module.read_bytes()
    triple, layout = target_header(ir.decode("ascii"))
    check = runner.run([kernel, "check-entry"], input=wire, phase="independent_lean_check")
    checked = json.loads(check["stdout"])
    kernel_identity(checked, protocol)
    replay = runner.run([kernel, "llvm-build", triple, layout], input=wire,
                        phase="independent_llvm_build")
    response = json.loads(replay["stdout"])
    (work / "response.json").write_text(replay["stdout"])
    return checked_ir(checked, response, protocol, ir)


def kernel_identity(response, protocol):
    """Require the two independent operations to identify the kernel they used."""
    if (not isinstance(response, dict) or type(response.get("version")) is not int
            or response["version"] != protocol or response.get("ok") is not True
            or "lean_source" in response):
        raise ValueError("unexpected kernel response for a numerical experiment")
    identity = response.get("kernel")
    if (not isinstance(identity, dict) or not isinstance(identity.get("sources"), str)
            or not re.fullmatch(r"[0-9a-fA-F]{16}", identity["sources"])
            or not isinstance(identity.get("lean"), str) or not identity["lean"]):
        raise ValueError("missing or malformed kernel build identity")
    return identity


def checked_ir(checked, response, protocol, ir):
    if kernel_identity(checked, protocol) != kernel_identity(response, protocol):
        raise ValueError("kernel build changed between check-entry and llvm-build")
    triple, layout = target_header(ir.decode("ascii"))
    llvm = response.get("llvm")
    if (not isinstance(llvm, dict) or llvm.get("kind") != "storage-gemm-program"
            or llvm.get("verification_endpoint") != "modeled-llvm-bytes"
            or llvm.get("triple") != triple or llvm.get("layout") != layout
            or not isinstance(llvm.get("ir"), str) or llvm["ir"].encode() != ir):
        raise ValueError("wire replay differs from the public LLVM handoff")
    return llvm["ir"]


def check_execution(result, expect_failure):
    diagnostic = result["stderr"]
    mismatch = "uncaught exception: E_NATIVE_EXPECT: stored bit pattern differs at cell (0, 0): "
    if (result["returncode"] != int(expect_failure) or result["stdout"]
            or (expect_failure and (len(diagnostic.splitlines()) != 1 or not diagnostic.startswith(mismatch)))
            or (not expect_failure and diagnostic)):
        raise ValueError("unexpected result from the checked numerical program")


def target_header(ir):
    target = []
    for field, line in zip(("triple", "datalayout"), ir.splitlines()[:2], strict=True):
        match = re.fullmatch(r'target ' + field + r' = "((?:\\[0-9A-Fa-f]{2})+)"', line)
        if not match:
            raise ValueError("unexpected LLVM target header")
        target.append(bytes.fromhex(match[1].replace("\\", "")).decode("ascii"))
    return target


ENTRY = """entry:
  %arena = call ptr @vq_storage_new(i64 9223372036854775807)
  %created = icmp ne ptr %arena, null
  br i1 %created, label %next0, label %unavailable
"""
CLEANUP = """  call void @vstorage_delete(ptr %arena)
  ret i32 0
failed:
  call void @vstorage_delete(ptr %arena)
  ret i32 1
unavailable:
  ret i32 1
}
"""


def boundaries(ir, family):
    """Fail closed on a changed control flow, operation order or cleanup."""
    count, operations, checks = PROFILES[family]
    declaration = "define i32 @main() {\n"
    if ir.count("define ") != 1 or declaration not in ir:
        raise ValueError("expected one storage entry")
    header, body = ir.split(declaration)
    target_header(header)
    if not body.startswith(ENTRY) or not body.endswith(CLEANUP):
        raise ValueError("unexpected allocation or cleanup")
    lines = body[len(ENTRY):-len(CLEANUP)].splitlines()
    if len(lines) % 4 != 1 or lines[-1] != f"next{len(lines) // 4}:":
        raise ValueError("unexpected final block")
    calls = []
    for i in range(len(lines) // 4):
        label, call, status, branch = lines[i * 4:i * 4 + 4]
        match = re.fullmatch(rf"  %status{i} = call i32 @vq_storage_([a-z0-9_]+)"
                             r"\(ptr %arena, i64 ([0-9]+)(?:, i64 [0-9]+)*\)", call)
        if (not match or label != f"next{i}:" or status != f"  %ok{i} = icmp eq i32 %status{i}, 0"
                or branch != f"  br i1 %ok{i}, label %next{i + 1}, label %failed"):
            raise ValueError(f"unexpected LLVM storage block {i}")
        calls.append((match[1], int(match[2])))
    end = len(calls) - count - checks
    start = end - len(operations)
    if (start < count or any(op not in ("allocate", "fill", "store") for op, _ in calls[:start])
            or [i for op, i in calls[:start] if op == "allocate"] != list(range(count))
            or tuple(op for op, _ in calls[start:end]) != operations
            or calls[end:] != [("expect", count - 1)] * checks + [("drop", i) for i in reversed(range(count))]):
        raise ValueError(f"unexpected {family} setup, operation sequence or drops")
    return header, body, start, end


def instrument(ir, family):
    """Preserve the full lifecycle. Loop only the checked compute blocks in reuse mode."""
    header, body, start, end = boundaries(ir, family)
    begin = f"""  call void @bench_begin(i32 %scope, i64 %reps, i8 zeroext %checking)
  br label %repeat
repeat:
  %iteration = phi i64 [ 0, %next{start} ], [ %following, %next{end} ]
"""
    stop = """  %following = add i64 %iteration, 1
  %more = icmp ult i64 %following, %reps
  br i1 %more, label %repeat, label %verified
verified:
  call void @bench_stop()
  call void @bench_verify(ptr %arena, i64 %reps)
"""
    reused = body
    for i, extra in ((start, begin), (end, stop)):
        mark = f"next{i}:\n"
        reused = reused.replace(mark, mark + extra, 1)
    return (header + "declare void @bench_begin(i32, i64, i8 zeroext)\n"
            "declare void @bench_stop()\ndeclare void @bench_verify(ptr, i64)\n\n"
            "define i32 @generated_once() {\n" + body +
            "\ndefine i32 @generated_reuse(i32 %scope, i64 %reps, i8 zeroext %checking) {\n" + reused)


def instrument_tree_failure(normal, failure):
    """Require the single flipped real bit in the first output assertion."""
    _, _, _, end = boundaries(normal, "contraction_trees")
    _, failed, _, _ = boundaries(failure, "contraction_trees")
    first = f"  %status{end} = call i32 @vq_storage_expect("
    before, call = normal.split(first)
    args, after = call.split(")", 1)
    prefix, real, imag = args.rsplit(", i64 ", 2)
    if failure != f"{before}{first}{prefix}, i64 {int(real) ^ 1}, i64 {imag}){after}":
        raise ValueError("unexpected failure program")
    return instrument(normal, "contraction_trees") + "\ndefine i32 @generated_failure() {\n" + failed


def compile_ir(runner, work, ir):
    module = work / "instrumented.ll"
    module.write_text(ir)
    obj = work / "instrumented.o"
    sdk = os.environ.get("LLVM_SYS_231_PREFIX")
    clang = Path(sdk) / "bin/clang" if sdk else "clang"
    if sdk and not clang.is_file():
        raise ValueError(f"the LLVM SDK {sdk} has no Clang, and another one would change the measurement")
    runner.run([clang, "-O3", "-c", module, "-o", obj], phase="instrumented_llvm_compile")
    return obj


def benchmark(runner, work, family, ir, header, instrument_gemm, prefix, cc, flags):
    harness = ROOT / "experiments" / family
    obj = compile_ir(runner, work, instrument(ir, family))
    exe = build_probe(runner, work, harness, header, instrument_gemm, prefix, cc, flags,
                      [obj, ROOT / "experiments/llvm_bench.c"])
    inspect = {"symbols.txt": ["nm", exe], "disassembly.txt": ["objdump", "-d", exe],
               "linked-libraries.txt": ["otool", "-L", exe] if sys.platform == "darwin" else ["ldd", exe]}
    for name, command in inspect.items():
        runner.run(command, required=False, phase="inspection", stdout_path=work / name)
    return exe


def build_probe(runner, work, harness, header, instrument_gemm, prefix, cc, flags, sources):
    native = ROOT / "lean-kernel/native"
    numerical = ROOT / "lean-kernel/numerical"
    adapter = ROOT / "llvm/runtime"
    (work / "case.h").write_text(header)
    instrument_gemm(numerical / "gemm.c", work / "instrumented_gemm.c")
    exe = work / "bench"
    runner.run([cc, *flags, "-ffp-contract=off", "-fno-fast-math",
                "-I", work, "-I", harness, "-I", native, "-I", numerical, "-I", prefix / "include",
                *sources, harness / "probe.c", native / "diagonal.c",
                work / "instrumented_gemm.c", adapter / "storage.c", adapter / "gemm.c",
                prefix / "lib/libopenblas.a", "-lm", "-pthread", "-o", exe],
               phase="generated_native_compile")
    return exe
