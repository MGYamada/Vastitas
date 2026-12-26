"""Compile and run the LLVM modules of the kernel fixtures.

The modules come from the test-only emitters of the kernel package, which use the
module printer of the compiler. The C runtime is the one that the compiler links.
"""
import os
from pathlib import Path
import re
import shlex
import subprocess

ROOT = Path(__file__).resolve().parents[1]
NATIVE = ROOT / "lean-kernel/native"
NUMERICAL = ROOT / "lean-kernel/numerical"
RUNTIME = ROOT / "llvm/runtime"
EMITTERS = ROOT / "lean-kernel/.lake/build/bin"
CC = shlex.split(os.environ.get("CC", "cc"))
STRICT = ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror"]


def run(args, *, cwd=ROOT, success=True, env=None, text=None):
    result = subprocess.run([str(arg) for arg in args], cwd=cwd, text=True, capture_output=True, env=env, input=text)
    if (result.returncode == 0) != success:
        raise RuntimeError(f"{args}: exit {result.returncode}\n{result.stdout}\n{result.stderr}")
    return result


def lean_target():
    """The clang of the pinned Lean toolchain, and the target triple and data layout of its modules."""
    clang = Path(run(["lean", "--print-prefix"], cwd=ROOT / "lean-kernel").stdout.strip()) / "bin/clang"
    probe = run([clang, "-x", "c", "-S", "-emit-llvm", "-", "-o", "-"], text="void probe(void) {}").stdout
    target = dict(re.findall(r'^target (triple|datalayout) = "([^"]+)"', probe, flags=re.M))
    return clang, [target["triple"], target["datalayout"]]


class Toolchain:
    """The C objects of the storage runtime, and clang of the pinned Lean toolchain for the modules."""

    def __init__(self, work, *, flags=(), openblas=None):
        self.work, self.flags = work, [*STRICT, *flags]
        self.clang, self.target = lean_target()
        include = ["-I", NATIVE, "-I", NUMERICAL]
        sources = [(NATIVE / "storage.c", ["-Dvstorage_delete=vstorage_free_arena"]), (NATIVE / "diagonal.c", []),
                   (RUNTIME / "storage.c", ["-Dvq_storage_new=unused_storage_new"])]
        self.libraries = []
        if openblas is not None:
            sources += [(RUNTIME / "gemm.c", []),
                        (NUMERICAL / "gemm.c", ["-ffp-contract=off", "-fno-fast-math", "-I", openblas / "include"])]
            self.libraries = [openblas / "lib/libopenblas.a", "-pthread", "-lm"]
        self.objects = []
        for index, (source, extra) in enumerate(sources):
            output = work / f"runtime-{index}.o"
            run([*CC, *self.flags, *include, *extra, "-c", source, "-o", output])
            self.objects.append(output)

    def emit(self, emitter, name, *args):
        """The text of the module that the emitter writes for an accepted fixture."""
        path = self.work / f"{name}.ll"
        run([EMITTERS / emitter, *args, path, *self.target])
        return path.read_text()

    def reject(self, emitter, name, *args):
        """A rejected fixture gives a diagnostic and no module."""
        path = self.work / f"{name}.ll"
        result = run([EMITTERS / emitter, *args, path, *self.target], success=False)
        assert "resource component rejected" in result.stderr and not path.exists(), result

    def execute(self, name, budget, failure=None):
        """Run the module of the name in an arena of `budget` bytes and return its eight counters."""
        program = self.work / name
        run([self.clang, "-Werror=override-module", "-c", f"{name}.ll", "-o", f"{name}.o"], cwd=self.work)
        run([*CC, *self.flags, f"-DTEST_ARENA_BYTES={budget}", "-I", NATIVE, NATIVE / "test_arena.c", f"{name}.o",
             *self.objects, *self.libraries, "-o", program], cwd=self.work)
        result = run([program], cwd=self.work, success=failure is None)
        if failure is None:
            assert not result.stderr, result
        else:
            assert failure in result.stderr, result
        match = re.fullmatch(r"counters((?: \d+){8})\n", result.stdout)
        assert match, result
        return [int(item) for item in match[1].split()]


def calls(module, name):
    """How many calls of one storage operation the module contains."""
    return module.count(f"call i32 @vq_storage_{name}(")
