#!/usr/bin/env python3
"""Exercise the unpacked compiler from an isolated caller on the build host.

The installation must be a disposable writable copy, as Lake caches compiled
runtimes inside it. Run under a network sandbox to test network independence.
"""
import argparse
import contextlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


@contextlib.contextmanager
def absent(path):
    hidden = path.with_name(path.name + ".displaced")
    if hidden.exists():
        raise ValueError(f"test destination exists: {hidden}")
    path.rename(hidden)
    try:
        yield
    finally:
        hidden.rename(path)


def qualify(bundle, work):
    home = work / "empty-home"
    home.mkdir()
    caller = work / "independent project"
    caller.mkdir()
    commands = work / "bin"
    commands.mkdir()
    (commands / "vastitas").symlink_to(os.path.relpath(bundle / "bin/vastitas", commands))
    # A development checkout, separately installed tools and the network
    # proxies of the builder must have no part in the caller's environment.
    env = {"PATH": f"{commands}:/usr/bin:/bin", "HOME": str(home), "LANG": "C",
           "ELAN_HOME": str(home / "missing-elan"), "VASTITAS_KERNEL": str(home / "missing-kernel"),
           "VASTITAS_KERNEL_ROOT": str(home / "missing-sources"), "TMPDIR": str(work)}
    def run(*args, expected=0, diagnostic=None):
        proc = subprocess.run(args, cwd=caller, env=env, capture_output=True, text=True, timeout=600)
        if proc.returncode != expected or diagnostic and diagnostic not in proc.stderr:
            raise ValueError(f"{args}: exit {proc.returncode}, expected {expected}\n{proc.stdout}\n{proc.stderr}")
        return proc

    (caller / "main.vast").write_text("fn main() -> Int { 42 }\n")
    shutil.copytree(ROOT / "examples/packages/numerical/gemm-coefficients", caller / "matrix")
    shutil.copyfile(ROOT / "tests/fixtures/lean_audit/id_prop.ndjson", caller / "proof.ndjson")
    run("vastitas", "audit-lean", "proof.ndjson")
    run("vastitas", "check", "main.vast")
    data = bundle / "share/vastitas"
    with absent(data / "openblas"):
        for flags in ((), ("--llvm-preview",)):
            run("vastitas", "build", "main.vast", *flags, "-o", "pure")
            run("./pure", expected=42)
        run("vastitas", "build", "--manifest-path", "matrix/Vastitas.toml", "--llvm-preview",
            "-o", "pure", expected=1, diagnostic="OpenBLAS")
        run("./pure", expected=42)
    for flags in ((), ("--llvm-preview",)):
        run("vastitas", "build", "--manifest-path", "matrix/Vastitas.toml", *flags, "-o", "matrix-program")
        run("./matrix-program")
    (caller / "invalid.vast").write_text("fn main() -> Int { false }\n")
    run("vastitas", "build", "invalid.vast", "-o", "pure", expected=1)
    run("./pure", expected=42)
    with absent(data / "lean-kernel/.lake/build/bin/vastitas-kernel"):
        run("vastitas", "check", "main.vast", expected=1, diagnostic="missing executable")
    print("Relocated check, nanoda audit, both pure and GEMM backends, and component rejection passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--installation", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vastitas-qualification-") as tmp:
        qualify(args.installation.resolve(strict=True), Path(tmp).resolve())


if __name__ == "__main__":
    main()
