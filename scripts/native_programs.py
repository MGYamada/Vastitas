"""Compile and run the LLVM modules of the kernel fixtures.

The modules come from the test-only emitters of the kernel package, which use the
module printer of the compiler. The runtime comes from the compiler's checked instruction definitions.
"""
from functools import lru_cache
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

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


@lru_cache(maxsize=1)
def lean_target():
    """The clang of the pinned Lean toolchain, and the target triple and data layout of its modules."""
    clang = Path(run(["lean", "--print-prefix"], cwd=ROOT / "lean-kernel").stdout.strip()) / "bin/clang"
    probe = run([clang, "-x", "c", "-S", "-emit-llvm", "-", "-o", "-"], text="void probe(void) {}").stdout
    target = dict(re.findall(r'^target (triple|datalayout) = "([^"]+)"', probe, flags=re.M))
    return clang, [target["triple"], target["datalayout"]]


@lru_cache(maxsize=1)
def prepare_runtime():
    run(["lake", "build", "+cli.Runtime.Header"])


def numerical_sources():
    """Generator and declaration inputs retained with numerical experiments."""
    return [ROOT / name for name in ("lean-kernel/native/storage.h", "lean-kernel/native/diagonal.h",
            "lean-kernel/numerical/gemm.h", "cli/Runtime.lean", "scripts/emit_runtime.lean",
            "scripts/native_programs.py", "lean-toolchain")] + sorted((ROOT / "cli/Runtime").glob("*.lean"))


def openblas_probe(work):
    prepare_runtime()
    path = work / "openblas-abi.c"
    path.write_text(run(["lake", "env", "lean", "--run", "scripts/emit_runtime.lean", "--openblas-abi"]).stdout)
    return path


@lru_cache(maxsize=8)
def _runtime_ir(parts):
    """Share the unmodified production module across cases in a single run."""
    prepare_runtime()
    _, target = lean_target()
    with tempfile.TemporaryDirectory(prefix="vastitas-runtime-") as temporary:
        path = Path(temporary) / "runtime.ll"
        run(["lake", "env", "lean", "--run", "scripts/emit_runtime.lean", *target, path, *parts])
        return path.read_text()


def runtime_ir(work, *parts):
    """Keep the module before any test-only interposition."""
    module = _runtime_ir(parts)
    (work / ("-".join(parts) + ".ll")).write_text(module)
    return module


def check_no_contraction(obj):
    """Inspect generated arithmetic before linking any vendor kernels."""
    code = run(["objdump", "-d", obj]).stdout.lower()
    for op in ("mul", "add"):
        if not re.search(rf"\b(?:f{op}|v?{op}[ps][sd])\b", code):
            raise ValueError(f"no floating {op} instruction found in {obj}")
    fused = re.search(r"\bv?f(?:n?m(?:add|sub)|ml[as])\w*\b", code)
    if fused:
        raise ValueError(f"contracted operation {fused[0]} in {obj}")


def runtime_object(work, name, module, *, rename=(), sanitize=False):
    """Rename only the selected symbols in a private copy for observing a call."""
    for symbol, replacement in rename:
        if f"@{symbol}(" not in module or f"@{replacement}(" in module:
            raise ValueError(f"unexpected runtime interposition site: {symbol}")
        module = module.replace(f"@{symbol}(", f"@{replacement}(")
    path = work / f"{name}.ll"
    obj = work / f"{name}.o"
    if sanitize:
        # IR input bypasses Clang's frontend, so mark the generated definitions
        # explicitly before running the address sanitizer instrumentation.
        module = re.sub(r"^(define [^\n]+) \{$", r"\1 sanitize_address {", module, flags=re.M)
        if " sanitize_address {" not in module:
            raise ValueError("no runtime definitions to instrument")
    path.write_text(module)
    clang, _ = lean_target()
    # Apple Clang's ASan and the toolchain's compiler-rt use different ABI
    # versions. Use the same compiler as the harness for instrumented builds.
    compiler = [*CC, "-Wno-override-module"] if sanitize and "clang" in run([*CC, "--version"]).stdout.lower() else [
        clang, "-Werror=override-module"]
    run([*compiler, "-O2", *(["-fsanitize=address"] if sanitize else []), "-c", path, "-o", obj])
    return obj


class Toolchain:
    """Storage runtime, optional numerical adapter and the toolchain's clang."""

    def __init__(self, work, *, flags=(), openblas=None):
        self.work, self.flags = work, [*STRICT, *flags]
        self.clang, self.target = lean_target()
        self.module = runtime_ir(work, "storage", *(["gemm"] if openblas is not None else []))
        self.objects = [runtime_object(work, "observed-storage", self.module, rename=[
            ("vstorage_delete", "vstorage_free_arena"), ("vq_storage_new", "unused_storage_new")],
            sanitize=any(flag.startswith("-fsanitize=address") for flag in flags))]
        self.libraries = []
        if openblas is not None:
            run([*CC, *self.flags, "-I", openblas / "include", "-fsyntax-only", openblas_probe(work)])
            self.libraries = [openblas / "lib/libopenblas.a", "-pthread", "-lm"]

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
