#!/usr/bin/env python3
"""Run the LLVM module of each checked indexed Core fixture as a native program.

`check_indexed_codegen.lean` checks the fixtures, lowers them on the route of the
compiler and prints their modules. Each program links the integer and primitive
runtime of `vastitas build`. Its result is compared as a whole integer.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from native_programs import CC, ROOT, RUNTIME, lean_target, run

KERNEL = ROOT / "lean-kernel"
FIXTURES = {
    "package": 2,
    "primitives": 42,
    "scalar": 999999999999999999999999999999999999999997,
    "global_witness": 0,
    "opened_object": 41,
    "multiple_fields": 0,
    "source_declarations": 7,
    "source_types": 13,
    "functions": 42,
    "function_objects": 10,
    "function_private": 9,
    "function_bodies": 2,
    "function_scalars": 999999999999999999999999999999999999999997,
    "function_fields": 3,
    "dispatch": 42,
    "dispatch_contract": 42,
    "dispatch_nominal": 17,
    "dispatch_pair": 1,
    "authority": 42,
    "authority_transfer": 42,
    "authority_repaired": 42,
    "authority_empty": 5,
    "smooth_programs": 42,
    "smooth_cotangent_programs": 42,
    "smooth_metric_programs": 42,
    "smooth_reverse_programs": 42,
    "smooth_reverse_extended": 42,
    "frame_programs": 42,
    "spectral_programs": 42,
    "spectral_reverse_programs": 42,
    "spectral_average_programs": 42,
}
# The exact families have primitives of the linked runtime.
EXACT = ("smooth_", "frame_", "spectral_")
REGRESSIONS = ["IndexedCore", "IndexedPackageSemantic", "IndexedSource", "IndexedSourceType", "IndexedSourceBody",
               "IndexedFunction", "IndexedDispatch", "IndexedAuthority", "SmoothObject", "Cotangent", "MetricForm",
               "ReverseCore", "Frame", "Spectral", "Average"]
RUNTIMES = ["Indexed", "Algebra", "Smooth", "Frame", "Spectral", "Primitive"]


class Linker:
    def __init__(self, work, clang):
        self.work, self.clang = work, clang
        prefix = clang.parents[1]
        self.leanc = prefix / "bin/leanc"
        self.sdk = (["-isysroot", run(["xcrun", "--show-sdk-path"]).stdout.strip()] if sys.platform == "darwin" else [])
        run([self.leanc, *self.sdk, "-O2", "-c", RUNTIME / "primitive.c", "-o", work / "primitive.o"])
        # The probe reads the whole integer before the exit status consumes it.
        run([self.leanc, *self.sdk, "-O2", "-Dvastitas_exit_status_v1=original_exit_status",
             "-c", RUNTIME / "exact.c", "-o", work / "exact.o"])
        run([*CC, *self.sdk, "-std=c11", "-O2", "-I", prefix / "include",
             "-c", ROOT / "llvm/fixtures/BoxedResultProbe.c", "-o", work / "probe.o"])
        directory = KERNEL / ".lake/build/ir/VastitasKernel"
        self.objects = [work / "exact.o", work / "probe.o", work / "primitive.o",
                        *(directory / f"{name}Runtime.c.o.export" for name in RUNTIMES)]

    def check(self, name, expected):
        module = (self.work / f"{name}.ll").read_text()
        # A program names a primitive of the runtime only if its fixture needs one.
        exact = "vastitas_initialize_primitives_v1" in module
        if name.startswith(EXACT) and not exact:
            raise ValueError(f"{name}: the module calls no primitive")
        program = self.work / name
        run([self.clang, "-Werror=override-module", "-c", f"{name}.ll", "-o", f"{name}.o"], cwd=self.work)
        run([self.leanc, *self.sdk, f"{name}.o", *self.objects, "-o", program], cwd=self.work)
        # The entry of a literal gives the process status itself, and its comment the literal.
        status = f"; status {expected}\n" in module
        for candidate, verdict in [(expected, "match"), (expected + 256, "mismatch")]:
            child = subprocess.run([program], cwd=self.work, capture_output=True, text=True,
                                   env={**os.environ, "VASTITAS_TEST_EXPECT_INTEGER": str(candidate)})
            output = "" if status else verdict + "\n"
            if (child.returncode, child.stdout, child.stderr) != (expected % 256, output, ""):
                raise ValueError(f"{name}: expected {expected}, got {child}")


def main():
    run(["lake", "-d", "lean-kernel", "build", *(f"VastitasKernel.{name}Regression" for name in REGRESSIONS),
         "VastitasKernel.LoweringSupport", *(f"VastitasKernel.{name}Runtime:c.o" for name in RUNTIMES)])
    clang, target = lean_target()
    with tempfile.TemporaryDirectory(prefix="vastitas-indexed-") as directory:
        work = Path(directory)
        emitted = run(["lake", "env", "lean", "--run", ROOT / "scripts/check_indexed_codegen.lean", work, *target],
                      cwd=KERNEL).stdout.splitlines()
        values = {name: int(value) for name, value in map(str.split, emitted)}
        if values != FIXTURES:
            raise ValueError(f"the LLVM semantics gives other results: {values}")
        linker = Linker(work, clang)
        with ThreadPoolExecutor(4) as pool:
            for _ in pool.map(lambda item: linker.check(*item), FIXTURES.items()):
                pass
    print(f"indexed Core: all {len(FIXTURES)} standalone native fixtures passed")


if __name__ == "__main__":
    main()
