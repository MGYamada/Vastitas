#!/usr/bin/env python3
"""Run the LLVM module of each checked indexed Core fixture as a native program.

`check_indexed_codegen.lean` checks the fixtures, lowers them on the route of the
compiler and prints their modules. Each program links the integer and primitive
runtime of `vastitas build`. Its result is compared as a whole integer.
"""
from concurrent.futures import ThreadPoolExecutor
import math
import os
import random
import struct
from pathlib import Path
import subprocess
import sys
import tempfile

from native_programs import CC, ROOT, lean_target, run, runtime_ir, runtime_object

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


def conversion_cases():
    """Probe ties on both sides, carries, overflow and the immediate/heap boundary."""
    rng = random.Random(1251264)
    for width, fraction, bias, fmt in [(32, 23, 127, ">f"), (64, 52, 1023, ">d")]:
        sign = 1 << (width - 1)
        inf = (2 * bias + 1) << fraction
        magnitudes = {0, 1, (1 << 4096) - 1}
        for k in sorted({fraction, fraction + 1, 31, 32, 53, 62, 63, 64, 65, 100, bias - 1, bias, bias + 1}):
            for edge in [1 << k, (1 << k) - 1, ((1 << k) + (1 << max(k - fraction, 0)))]:
                gap = 1 << max(0, k - fraction - 1)
                for offset in [-gap, 0, gap]:
                    magnitudes.update(edge + offset + delta for delta in [-1, 0, 1])
        for _ in range(512):
            magnitudes.add(rng.getrandbits(rng.randrange(1, bias+3)))
        for m in sorted(magnitudes):
            # Round on the integer grid before using Python's double.
            # That excludes double rounding of large integers to binary32.
            grid = 1 << max(m.bit_length() - 1 - fraction, 0)
            q, r = divmod(m, grid)
            nearest = (q + (2*r > grid or (2*r == grid and q % 2))) * grid
            bits = inf if nearest >= 1 << (bias + 1) else int.from_bytes(struct.pack(fmt, nearest), "big")
            yield f"r {width} {bits:x} {m}"
            if m:
                yield f"r {width} {bits | sign:x} {-m}"
        values = {0, 1, (1 << fraction) - 1, 1 << fraction, inf - 1, inf, inf + 1, sign - 1}
        for exponent in [-1, 0, 1, 30, 31, 32, fraction, 62, 63, 64, bias]:
            for delta in [-1, 0, 1]:
                values.add(((exponent + bias) << fraction) + delta)
        values.update(rng.randrange(sign) for _ in range(1024))
        for bits in sorted(values):
            for raw in [bits, bits | sign]:
                x = struct.unpack(fmt, raw.to_bytes(width // 8, "big"))[0]
                yield f"f {width} {raw:x} {math.floor(x) if math.isfinite(x) else 0}"


class Linker:
    def __init__(self, work, clang):
        self.work, self.clang = work, clang
        prefix = clang.parents[1]
        self.leanc = prefix / "bin/leanc"
        self.sdk = (["-isysroot", run(["xcrun", "--show-sdk-path"]).stdout.strip()] if sys.platform == "darwin" else [])
        # The probe reads the whole integer before the exit status consumes it.
        module = runtime_ir(work, "exact", "primitive")
        runtime = runtime_object(work, "observed", module,
                                 rename=[("vastitas_exit_status_v1", "original_exit_status")])
        run([*CC, *self.sdk, "-std=c11", "-O2", "-I", prefix / "include",
             "-c", ROOT / "llvm/fixtures/BoxedResultProbe.c", "-o", work / "probe.o"])
        directory = KERNEL / ".lake/build/ir/VastitasKernel"
        self.objects = [runtime, work / "probe.o",
                        *(directory / f"{name}Runtime.c.o.export" for name in RUNTIMES)]

    def conversions(self):
        path = self.work / "conversions"
        run([*CC, *self.sdk, "-std=c11", "-O2", "-I", self.clang.parents[1] / "include",
             "-I", KERNEL / "native", "-c", ROOT / "llvm/fixtures/ScalarConversions.c", "-o", path.with_suffix(".o")])
        run([self.leanc, *self.sdk, path.with_suffix(".o"), *self.objects, "-o", path])
        cases = list(conversion_cases())
        result = run([path], text="\n".join(cases) + "\n")
        if result.stdout != f"{len(cases)}\n" or result.stderr:
            raise ValueError("incomplete scalar conversion probe")
        print(f"represented scalars: {len(cases)} independent conversion cases passed")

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
        linker.conversions()
        with ThreadPoolExecutor(4) as pool:
            for _ in pool.map(lambda item: linker.check(*item), FIXTURES.items()):
                pass
    print(f"indexed Core: all {len(FIXTURES)} standalone native fixtures passed")


if __name__ == "__main__":
    main()
