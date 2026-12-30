"""Create the Lake source distribution from a checkout, without build caches."""
import argparse
import gzip
import io
import re
import subprocess
import tarfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
DIRECTORIES = {"cli", "config", "lean-kernel", "examples", "tests",
               "stdlib", "monad", "nature", "llvm", "scripts"}
# Historical controls and their private include are useful in the checkout.
# Exclude them so a build of the source archive exercises the generated runtime.
RUNTIME_CONTROLS = {"llvm/runtime/storage_abi.h", "llvm/runtime/streams.h",
                    "lean-kernel/native/storage.c", "lean-kernel/native/diagonal.c",
                    "lean-kernel/native/diagonal_kernels.inc", "llvm/runtime/storage.c",
                    "llvm/runtime/exact.c", "llvm/runtime/extent.c", "llvm/runtime/output.c",
                    "llvm/runtime/primitive.c"}
REQUIRED = {"cli/Runtime/Gemm.lean", "cli/Runtime/Scalar.lean", "cli/Runtime/OpenBLAS.lean",
            "config/midir-runtime.toml", "lean-kernel/native/runtime_abi.h", "scripts/emit_runtime.lean", "LICENSE", "README.md", "rust-toolchain.toml",
            "lakefile.lean", "lake-manifest.json", "lean-toolchain", "cli/Main.lean", "cli/argv.c",
            "cli/Kernel.lean", "cli/Driver.lean", "cli/Embedded.lean", "cli/embedded.c", "cli/Identity/Main.lean",
            "cli/Frontend.lean", "cli/Frontend/Syntax.lean", "cli/Frontend/Lexer.lean", "cli/Frontend/Wire.lean",
            "cli/Frontend/Tests.lean", "tests/package_frontend.lean", "tests/fixtures/packages-v013/programs.json",
            "tests/fixtures/packages-v017/output.json",
            "cli/Frontend/Surface.lean", "cli/Frontend/StdIO.lean", "cli/Frontend/MacroTests.lean",
            "lean-kernel/VastitasKernel/Effects/Wire.lean", "lean-kernel/VastitasKernel/Effects/LLVM.lean",
            "cli/Runtime/Streams.lean", "cli/Runtime/Input.lean", "cli/Runtime/Values.lean",
            "cli/Runtime/Text.lean", "tests/fixtures/stdio-input/host.h", "monad/src/io/mod.vast", "monad/src/error/mod.vast", "stdlib/src/utf8/mod.vast",
            "examples/packages/stdio/Vastitas.toml", "examples/packages/stdio/src/main.vast", "tests/stdio.lean",
            "scripts/benchmark_stdio.py", "tests/fixtures/stdio-input/batch.vast",
            "tests/fixtures/stdio-input/baseline.c", "tests/fixtures/stdio-input/verify.c",
            "tests/fixtures/stdio-input/faults.c",
            "cli/Runtime/FileHandle.lean", "cli/Runtime/FileTransfer.lean", "cli/Runtime/FileRead.lean",
            "cli/Runtime/FileSeek.lean", "cli/Runtime/IOError.lean", "lean-kernel/VastitasKernel/Effects/Files.lean",
            "lean-kernel/VastitasKernel/Effects/Bytes.lean", "lean-kernel/VastitasKernel/Effects/Paths.lean",
            "monad/src/fs/mod.vast", "stdlib/src/path/mod.vast", "stdlib/src/ffi/mod.vast",
            "stdlib/src/os/mod.vast", "stdlib/src/os/unix/mod.vast", "stdlib/src/os/unix/ffi/mod.vast",
            "examples/packages/file-io/Vastitas.toml", "examples/packages/file-io/src/main.vast",
            "scripts/benchmark_file_io.py", "scripts/test_benchmark_file_io.py", "tests/file_io.lean",
            "tests/fixtures/file-io/abi.c", "tests/fixtures/file-io/idle.vast", "tests/fixtures/file-io/timing.c",
            "tests/fixtures/file-io/baseline.c", "tests/fixtures/file-io/count.c", "tests/fixtures/file-io/copy.vast",
            "tests/fixtures/file-io/whole.vast", "tests/fixtures/file-io/faults.c", "tests/fixtures/file-io/faults.vast",
            "tests/fixtures/flat-v017/main.vast", "tests/fixtures/flat-v017/request.json",
            "tests/fixtures/flat-v017/revision.json",
            "tests/flat_frontend.lean", "tests/fixtures/flat-v012/main.vast",
            "tests/fixtures/flat-v012/compute.vast", "tests/fixtures/flat-v012/twice.vast",
            "tests/fixtures/flat-v012/request.json", "tests/fixtures/flat-v012/revision.json",
            "cli/Platform.lean", "cli/platform.h", "cli/platform.c", "cli/Process.lean", "cli/process_io.c",
            "cli/Files.lean", "cli/files_io.c", "cli/Audit.lean", "config/nanoda-internal-audit.json",
            "cli/Tests.lean", "cli/LLVM/Generate.lean", "cli/LLVM/Main.lean", "llvm/connection/Cargo.toml",
            "llvm/connection/Cargo.lock", "tests/Main.lean", "lean-kernel/lakefile.toml", "lean-kernel/lake-manifest.json",
            "lean-kernel/compiler-limits.json",
            "lean-kernel/VastitasKernel/CanonicalTemplate.lean",
            "lean-kernel/VastitasKernel/IndexedStructureImages.lean",
            "lean-kernel/VastitasKernel/IndexedRelativeAudit.lean",
            "lean-kernel/lean-toolchain", "lean-kernel/Main.lean", "scripts/build_stdlib_package.py",
            "scripts/check_llvm_host.py", "scripts/measure_cli_profiles.py", "scripts/check_cli_migration.py", "scripts/native_launcher.sh", "scripts/package_source.py",
            "scripts/test_package_source.py", "tests/fixtures/llvm-cli/main.vast",
            "tests/fixtures/llvm-cli/Vastitas.toml", "tests/llvm_migration.lean", "tests/ReverseResults.lean"}
IMPORT = re.compile(r"^import ((?:cli|tests)(?:\.\w+)+)$", re.MULTILINE)
VERSION = re.compile(r'^  version := v!"([^"]+)"$', re.MULTILINE)
# The archive omits `lean/`. This file in it names the proof oracle of the same
# sources for `cli/Identity.lean`, which reads the directory in a checkout and has
# the same lists.
ORACLE_DIGEST = "config/oracle-sources.txt"
ORACLE_DIRECTORIES = ("lean-kernel/VastitasKernel", "lean/VastitasOracle")
ORACLE_FILES = ("lean-kernel/compiler-limits.json",)
EXCLUDED = {".env", ".DS_Store", ".git", ".lake", "target", "__pycache__"}


def included(name):
    path = PurePosixPath(name)
    return (bool(path.parts) and not path.is_absolute() and ".." not in path.parts
            and name not in RUNTIME_CONTROLS and (name in REQUIRED or path.parts[0] in DIRECTORIES)
            and not any(p in EXCLUDED or p.startswith(".env.") for p in path.parts))


def package_version(root):
    """The version of the root package in `lakefile.lean`."""
    versions = VERSION.findall((root / "lakefile.lean").read_text(encoding="utf-8"))
    if len(versions) != 1:
        raise ValueError(f"expected one version in lakefile.lean, found {versions}")
    return versions[0]


def oracle_digest(root):
    """The FNV-1a digest that `oracle_source_digest%` embeds in the oracle."""
    names = {*ORACLE_FILES, *(path.relative_to(root).as_posix() for directory in ORACLE_DIRECTORIES
                              for path in (root / directory).rglob("*.lean"))}
    value = 0xcbf29ce484222325
    for name in sorted(names, key=str.encode):
        data = (root / name).read_bytes()
        for byte in b"%s\0%d\0%s" % (name.encode(), len(data), data):
            value = (value ^ byte) * 0x100000001b3 & 0xffffffffffffffff
    return f"{value:016x}"


def package(root, destination):
    names = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode().split("\0")
    # Include explicitly named build inputs in a working tree before their first
    # commit. Never glob untracked files, even under a source directory.
    files = REQUIRED | {name for name in names if name and included(name) and (root / name).exists()}
    missing = {name for name in REQUIRED if not (root / name).is_file()}
    # Lake would only find such a module missing after the distribution was unpacked.
    for name in files - missing:
        if name.startswith(("cli/", "tests/")) and name.endswith(".lean"):
            imports = IMPORT.findall((root / name).read_text(encoding="utf-8"))
            missing |= {module.replace(".", "/") + ".lean" for module in imports} - files
    missing |= {name for name in ORACLE_DIRECTORIES if not (root / name).is_dir()}
    if missing:
        raise ValueError(f"missing source inputs: {sorted(missing)}")
    version = package_version(root)
    # A gzip wrapper would otherwise store the output name and wall clock.
    with (destination.open("wb") as output,
          gzip.GzipFile(filename="", mode="wb", fileobj=output, mtime=0) as compressed,
          tarfile.open(fileobj=compressed, mode="w") as archive):
        for name in sorted(files):
            source = root / name
            if not source.is_file() or source.resolve() != source:
                raise ValueError(f"expected a regular source file: {name}")
            info = archive.gettarinfo(source, arcname=f"vastitas-{version}/{name}")
            info.uid = info.gid = info.mtime = 0
            info.uname = info.gname = ""
            with source.open("rb") as handle:
                archive.addfile(info, handle)
        info = tarfile.TarInfo(f"vastitas-{version}/{ORACLE_DIGEST}")
        data = f"{oracle_digest(root)}\n".encode()
        info.size = len(data)
        archive.addfile(info, io.BytesIO(data))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    package(ROOT, parser.parse_args().destination)
