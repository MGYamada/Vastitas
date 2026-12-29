#!/usr/bin/env python3
"""Execute checked internal storage IR through the module printer and the native runtime.

This is a regression harness, not the public wire or a user-facing interpreter.
"""
if not __debug__:
    raise RuntimeError("verification requires Python assertions; remove -O / PYTHONOPTIMIZE")

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile

from native_programs import CC, NATIVE, ROOT, STRICT, Toolchain, calls, run, runtime_object
from native_sanitizers import FLAGS as SANITIZER_FLAGS

EMITTER = "storage-native-fixture"


def unit(work, name, source, runtime):
    """Run one C test of the runtime under the sanitizers."""
    program = work / name
    run([*CC, *STRICT, *SANITIZER_FLAGS, NATIVE / source, runtime, "-lm", "-o", program])
    result = run([program])
    if source == "test_storage.c":
        # The flat ABI returns 1 and names the kind of error on stderr.
        # exchange_cells exercises the same failures for all four scalar types.
        errors = ["HANDLE", "LAYOUT", "SCALAR", "SCALAR", "OPERATION", "OPERATION", "BOUNDS", "BOUNDS", "OPERATION"]
        expected = [f"uncaught exception: E_NATIVE_{code}" for code in errors] * 4
        observed = [line.rsplit(": ", 1)[0] for line in result.stderr.splitlines()]
        assert observed == expected, result.stderr
    return result.stdout.strip()


def execute(tools, source, name, budget, failure, expected, check):
    path = tools.work / f"{name}.json"
    path.write_text(json.dumps(source))
    check(tools.emit(EMITTER, name, path))
    counters = tools.execute(name, budget, failure)
    assert counters[:6] == expected, (name, counters)
    assert counters[6] == 2 and counters[7] > 0, (name, counters)
    return (f"{name}: allocations/frees/live/peak/written/copied = {counters[:6]}; "
            f"metadata allocations/bytes = {counters[6:]}")


def statements(work_case):
    name, budget, failure, expected = work_case
    source = json.loads((ROOT / "tests/fixtures/storage.json").read_text())
    if name == "assertion_failure":
        source["statements"][6]["action"]["value"]["bits"] = 0

    def check(module):
        # Loans and transposition leave no operation. The copy has two flat views.
        assert "borrow" not in module and "transpose" not in module
        view = "i64 0, i64 2, i64 2, i64 2, i64 0"
        assert f"@vq_storage_copy(ptr %arena, i64 1, {view}, i64 2, {view})" in module, module
    return source, name, budget, failure, expected, check


def functions(work_case):
    name, budget, failure, expected = work_case
    source = json.loads((ROOT / "tests/fixtures/storage-functions.json").read_text())
    if name == "function_assertion_failure":
        function = next(f for f in source["functions"] if f["id"] == 3)
        function["body"][1]["action"]["value"]["bits"] = 0

    def check(module):
        # Both branch arms are in the module; only one runs. Synthetic all-body
        # probes and the unused complex function must not be emitted.
        assert calls(module, "allocate") == 4, module
    return source, name, budget, failure, expected, check


CASES = [*map(statements, [
    ("success", 128, None, [3, 3, 0, 128, 176, 64]),
    # The diagnostic names the view-relative cell and both exact payloads.
    ("assertion_failure", 128, "E_NATIVE_EXPECT: stored bit pattern differs at cell (1, 1): "
     "holds f64(0x1.8p1) = 3 [bits 4613937818241073152]; expected f64_bits(0) = 0\n", [1, 1, 0, 64, 32, 0]),
    ("allocation_failure", 64, "E_NATIVE_ALLOCATION", [2, 2, 0, 64, 112, 0]),
]), *map(functions, [
    ("functions", 128, None, [3, 3, 0, 128, 128, 64]),
    ("function_assertion_failure", 128, "E_NATIVE_EXPECT: stored bit pattern differs at cell (1, 0): "
     "holds f64(0x1.8p1) = 3 [bits 4613937818241073152]; expected f64_bits(0) = 0\n", [2, 2, 0, 128, 96, 64]),
    ("function_allocation_failure", 64, "E_NATIVE_ALLOCATION", [1, 1, 0, 64, 32, 0]),
])]


def main():
    run(["lake", "-d", "lean-kernel", "build", EMITTER])
    with tempfile.TemporaryDirectory(prefix="vastitas-storage-") as directory:
        work = Path(directory)
        tools = Toolchain(work, flags=SANITIZER_FLAGS)
        runtime = runtime_object(work, "storage-abi", tools.module, sanitize=True)
        observed = runtime_object(work, "observe-copy", tools.module, sanitize=True,
                                  rename=[("llvm.memcpy.p0.p0.i64", "observed_copy")])
        allocator = runtime_object(work, "observe-allocator", tools.module, sanitize=True,
                                   rename=[(f, "probe_" + f) for f in ("malloc", "calloc", "realloc", "free")])
        with ThreadPoolExecutor(4) as pool:
            units = [pool.submit(unit, work, *test) for test in [
                ("storage-test", "test_storage.c", runtime),
                ("allocator-test", "test_allocator.c", allocator),
                ("regroup-blocks-test", "test_regroup_blocks.c", observed),
                ("diagonal-test", "test_diagonal.c", runtime)]]
            programs = [pool.submit(execute, tools, *case) for case in CASES]
            for test in units + programs:
                print(test.result())

        # No module comes from an invalid schedule.
        source = json.loads((ROOT / "tests/fixtures/storage.json").read_text())
        del source["statements"][2]  # required fill: later read is uninitialized
        path = work / "rejected.json"
        path.write_text(json.dumps(source))
        tools.reject(EMITTER, "rejected", path)
    print("checked storage IR: native success, failure cleanup and uninitialized-input rejection passed")


if __name__ == "__main__":
    main()
