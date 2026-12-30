#!/usr/bin/env python3
"""Assemble a relocatable native Vastitas installation from the qualified host components."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
import tomllib

import build_openblas
import build_stdlib_package

ROOT = Path(__file__).resolve().parents[1]
OPENBLAS_LINK_INPUTS = ("include/cblas.h", "include/openblas_config.h", "lib/libopenblas.a")
LLVM_LICENSE = "8d85c1057d742e597985c7d4e6320b015a9139385cff4cbae06ffc0ebe89afee"


def copy(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)


def output(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def copy_toolchain(source, target):
    for name in ("bin", "include", "lib", "share", "LICENSE", "LICENSES"):
        path = source / name
        if path.is_dir():
            shutil.copytree(path, target / name, symlinks=True)
        else:
            copy(path, target / name)
    # Portable toolchains can use links between the copied components.
    for directory, dirs, files in os.walk(target):
        for name in dirs + files:
            path = Path(directory) / name
            if path.is_symlink() and (path.readlink().is_absolute() or
                                      not path.resolve(strict=True).is_relative_to(target)):
                raise ValueError(f"non-relocatable toolchain link: {path.relative_to(target)}")


def copy_rust_notices(destination):
    version = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    if output("rustc", "--version").split()[1] != version:
        raise ValueError(f"native distribution requires rustc {version}")
    docs = Path(output("rustc", "--print", "sysroot")) / "share/doc/rust"
    copy(docs / "COPYRIGHT-library.html", destination / "toolchain/COPYRIGHT-library.html")
    shutil.copytree(docs / "licenses", destination / "toolchain/licenses")
    triple = next(line.split()[1] for line in output("rustc", "-vV").splitlines() if line.startswith("host:"))
    metadata = json.loads(output("cargo", "metadata", "--locked", "--offline", "--format-version", "1",
                                 "--manifest-path", str(ROOT / "llvm/connection/Cargo.toml"),
                                 "--filter-platform", triple))
    for package in metadata["packages"]:
        if package["source"] is None:
            continue
        source = Path(package["manifest_path"]).parent
        notices = [p for p in source.iterdir() if p.is_file() and
                   p.name.lower().startswith(("license", "copying", "notice", "copyright"))]
        if not notices:
            raise ValueError(f"missing license files for {package['name']}")
        for notice in notices:
            copy(notice, destination / f"{package['name']}-{package['version']}" / notice.name)


def copy_libraries(data):
    """The kernel and library sources, and the generated root of `vastitas_std`.

    An archive holds no generator, so its library must be complete: a package
    can name the bundled `stdlib`, `nature` or `monad` as a path dependency.
    """
    tracked = subprocess.check_output(["git", "ls-files", "-z", "--", "lean-kernel", "stdlib", "nature", "monad"],
                                      cwd=ROOT)
    for raw in tracked.split(b"\0"):
        if raw:
            relative = Path(os.fsdecode(raw))
            # Programs use the runtime generator in the compiler. Keep the
            # kernel sources, ABI headers and licenses, omit native test code
            # and historical implementations used for comparisons.
            if (relative.parent in (Path("lean-kernel/native"), Path("lean-kernel/numerical"))
                    and relative.suffix in {".c", ".inc"}):
                continue
            copy(ROOT / relative, data / relative)
    for name, contents in build_stdlib_package.package_sources().items():
        path = data / "stdlib/target/package" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(contents)


def assemble(args, stage, work):
    data = stage / "share/vastitas"
    notices = stage / "share/licenses"
    pin = (ROOT / "lean-toolchain").read_text().strip()
    toolchain = pin.replace("/", "--").replace(":", "---")
    lean = args.lean_prefix.resolve(strict=True)
    lean_version = output(lean / "bin/lean", "--version")
    if not lean_version.startswith(f"Lean (version {pin.split(':v')[1]}, "):
        raise ValueError(f"unexpected Lean version: {lean_version}")
    if output(lean / "bin/nanoda_bin", "--help").splitlines()[0] != "nanoda_bin 0.4.19":
        raise ValueError("wrong nanoda_bin in the pinned Lean toolchain")
    if digest(args.llvm_license) != LLVM_LICENSE:
        raise ValueError("wrong license for LLVM 23.1.4")
    copy_toolchain(lean, data / "toolchains" / toolchain)
    copy(args.llvm_license, notices / "LLVM/LICENSE.TXT")
    copy(ROOT / "LICENSE", data / "LICENSE")
    copy(ROOT / "scripts/identifier_data/Unicode-LICENSE.txt", notices / "Unicode/LICENSE.txt")
    if platform.system() == "Darwin":
        if not args.zstd_license:
            raise ValueError("the macOS static LLVM build needs the zstd license")
        copy(args.zstd_license, notices / "zstd/LICENSE")
    copy_rust_notices(notices / "rust")
    copy_libraries(data)
    copy(ROOT / "lean-kernel/.lake/build/bin/vastitas-kernel", data / "lean-kernel/.lake/build/bin/vastitas-kernel")
    blas = args.openblas_prefix.resolve(strict=True)
    bundled_blas = data / "openblas"
    for name in (*OPENBLAS_LINK_INPUTS, "share/licenses/OpenBLAS/LICENSE", "vastitas-openblas.json"):
        copy(blas / name, bundled_blas / name)
    metadata = json.loads((bundled_blas / "vastitas-openblas.json").read_bytes())
    if metadata["sha256"] != build_openblas.SHA256 or metadata["version"] != build_openblas.VERSION:
        raise ValueError("unexpected OpenBLAS source pin")
    configuration = build_openblas.check_profile(bundled_blas, work, build_openblas.build_environment(os.environ))
    frontend = stage / "libexec/vastitas"
    copy(args.frontend, frontend)
    # libLLVM must be linked statically. A macOS install must also work
    # outside Homebrew and the original SDK directory.
    if platform.system() == "Darwin":
        deps = [line.strip().split(" (compatibility version")[0] for line in
                output("otool", "-L", frontend).splitlines()[1:]]
        if any(not dep.startswith(("/usr/lib/", "/System/Library/")) for dep in deps):
            raise ValueError(f"frontend uses a non-system dylib: {deps}")
    else:
        deps = output("ldd", frontend)
        if "not found" in deps or "libLLVM" in deps or "libclang" in deps:
            raise ValueError(f"unresolved or dynamic LLVM linkage in frontend: {deps}")

    launcher = stage / "bin/vastitas"
    launcher.parent.mkdir()
    pins = {name: digest(bundled_blas / name) for name in OPENBLAS_LINK_INPUTS}
    template = (ROOT / "scripts/native_launcher.sh").read_text()
    launcher.write_text(template.replace("@TOOLCHAIN@", toolchain).replace("@OPENBLAS_SHA256@", json.dumps(pins)))
    launcher.chmod(0o755)
    # This invokes the runtime LLVM version check on the actual bundled
    # executable. A source-only driver also fails before installation.
    probe = work / "probe.vast"
    probe.write_text("fn main() -> Int { 42 }\n")
    executable = work / "probe"
    output(launcher, "build", probe, "--llvm-preview", "-o", executable)
    if subprocess.run([executable], cwd=work).returncode != 42:
        raise ValueError("bundled LLVM executable did not return 42")
    metadata = {"compiler": output(launcher, "--version"), "llvm": "23.1.4", "lean": lean_version,
                "openblas": configuration, "host": f"{platform.system()}-{platform.machine()}",
                "openblas_inputs_sha256": pins,
                "frontend_sha256": digest(stage / "libexec/vastitas"),
                "kernel_sha256": digest(data / "lean-kernel/.lake/build/bin/vastitas-kernel")}
    (data / "components.json").write_text(json.dumps(metadata, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("frontend", "lean-prefix", "openblas-prefix", "llvm-license", "output"):
        parser.add_argument(f"--{option}", required=True, type=Path)
    parser.add_argument("--zstd-license", type=Path, help="license of zstd linked into the macOS LLVM driver")
    args = parser.parse_args()
    if (platform.system(), platform.machine()) not in {("Linux", "x86_64"), ("Darwin", "arm64")}:
        parser.error("supported hosts are Linux x86-64 and macOS arm64")
    path = args.output.absolute()
    if path.exists() or path.is_symlink():
        parser.error(f"output already exists: {path}")
    if any(path.resolve().is_relative_to(p.resolve()) for p in (args.lean_prefix, args.openblas_prefix)):
        parser.error("output must be outside the input toolchains")
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".vastitas-package-", dir=path.parent) as tmp:
        work = Path(tmp).resolve()
        stage = work / "installation"
        assemble(args, stage, work)
        stage.rename(path)
    print(path)


if __name__ == "__main__":
    main()
