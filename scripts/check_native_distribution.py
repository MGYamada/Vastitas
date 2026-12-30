#!/usr/bin/env python3
"""Exercise the unpacked compiler from an isolated caller on the build host.

The installation must be a disposable writable copy, as Lake caches compiled
runtimes inside it. Run under a network sandbox to test network independence.
"""
import argparse
import contextlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile

from check_llvm_host import check_macos_frontend
from package_native import OPENBLAS_LINK_INPUTS, digest

ROOT = Path(__file__).resolve().parents[1]


def check_baseline():
    if platform.system() == "Linux":
        release = platform.freedesktop_os_release()
        actual = (platform.machine(), release["ID"], release["VERSION_ID"],
                  os.confstr("CS_GNU_LIBC_VERSION"))
        expected = ("x86_64", "ubuntu", "24.04", "glibc 2.39")
    else:
        actual = (platform.system(), platform.machine(), platform.mac_ver()[0].split(".")[0])
        expected = ("Darwin", "arm64", "15")
    if actual != expected:
        raise ValueError(f"expected distribution baseline {expected}, found {actual}")
    print("Distribution baseline", *actual, flush=True)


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


def verify_openblas_inputs(data):
    pins = json.loads((data / "components.json").read_text()).get("openblas_inputs_sha256")
    if not isinstance(pins, dict) or set(pins) != set(OPENBLAS_LINK_INPUTS):
        raise ValueError("incomplete OpenBLAS component identities")
    for name in OPENBLAS_LINK_INPUTS:
        if digest(data / "openblas" / name) != pins[name]:
            raise ValueError(f"OpenBLAS component checksum mismatch: {name}")


def check_bundled_libraries(data, caller, run):
    """A package outside the archive depends on each library of the archive by path."""
    package = caller / "library user"
    package.mkdir()
    paths = {alias: os.path.relpath(data / name, package)
             for alias, name in (("std", "stdlib"), ("nature", "nature"), ("monad", "monad"))}
    (package / "Vastitas.toml").write_text(
        '[package]\nedition = "2026"\nname = "library_user"\nversion = "0.1.0"\nroot = "main.vast"\n\n'
        "[dependencies]\n" + "".join(f"{alias} = {{ path = {json.dumps(path)} }}\n" for alias, path in paths.items()))
    shutil.copyfile(ROOT / "examples/packages/stdlib/stdlib-arithmetic/main.vast", package / "main.vast")
    manifest = "library user/Vastitas.toml"
    run("vastitas", "check", "--manifest-path", manifest)
    run("vastitas", "build", "--manifest-path", manifest, "-o", "library-program")
    shown = run("./library-program").stderr
    if shown != "int_abs(int_sub(8, 50)) = 42\n":
        raise ValueError(f"unexpected output of the bundled standard library: {shown!r}")


def check_bundled_stdio(data, caller, run):
    """Resolve dependencies inside the relocated tree, from an unrelated working directory."""
    payload = bytes(range(256)) * 256 + b"\xff"
    (caller / "file-input").write_bytes(payload)
    (caller / "replacement").write_bytes(b"must not replace the first copy")
    for name, fixture, packages, cases in [
        ("stdio", "packages/stdio/src/main.vast", ["monad"],
         [("5\n", 0, "00000101\n", "x = 5\n"), ("bad\n", 1, "", ""), ("", 1, "", "")]),
        ("file-io", "packages/file-io/src/main.vast", ["monad"],
         [("file-input file-output\n", 0, f"{len(payload)}\n", ""),
          ("replacement file-output\n", 1, "", "")]),
        ("tokens", "book/programs/tokens.vast", ["monad", "stdlib"],
         [("λ あ🌱\n", 0, "λ あ🌱 2 true\n", "")]),
    ]:
        source = f"{name}.vast"
        shutil.copyfile(ROOT / "examples" / fixture, caller / source)
        args = [source]
        for package in packages:
            alias = "std" if package == "stdlib" else package
            args.extend(["--dep", f"{alias}={os.path.relpath(data / package, caller)}"])
        run("vastitas", "check", *args, "--native")
        run("vastitas", "build", *args, "-o", name)
        for stdin, status, stdout, stderr in cases:
            result = run(f"./{name}", stdin=stdin, expected=status)
            if (result.stdout, result.stderr) != (stdout, stderr):
                raise ValueError(f"{name}: unexpected output {result.stdout!r} {result.stderr!r}")
            if name == "file-io" and (caller / "file-output").read_bytes() != payload:
                raise ValueError("the bundled copy lost bytes or replaced an existing file")


def split_receipt(text):
    """The receipt that `build --mode` prints before its last line."""
    receipt, end = json.JSONDecoder().raw_decode(text)
    if not text[end:].startswith("\nbuilt "):
        raise ValueError(f"unexpected text after the receipt: {text[end:]!r}")
    return receipt


def check_verification_modes(oracle, caller, run):
    """The archive proves a program with the oracle of a checkout beside its kernel library (#1179)."""
    package = caller / "proved package"
    for name, text, dependencies in (
            ("answer", "pub fn plus_two(x: Int) -> Int { x + 2 }\n", ""),
            ("proved", "use answer::plus_two;\nfn main() -> Int { plus_two(40) }\n",
             '\n[dependencies]\nanswer = { path = "../answer" }\n')):
        root = "lib.vast" if name == "answer" else "main.vast"
        (package / name).mkdir(parents=True)
        (package / name / root).write_text(text)
        (package / name / "Vastitas.toml").write_text(
            f'[package]\nedition = "2026"\nname = "{name}"\nversion = "0.1.0"\nroot = "{root}"\n' + dependencies)
    manifest = "proved package/proved/Vastitas.toml"
    command = ("vastitas", "build", "--manifest-path", manifest)
    # The compiler also knows the checkout that built it, so the selected directory must decide.
    run(*command, "--mode=fast", "-o", "unproved", expected=1, oracle=caller / "missing-oracle",
        diagnostic="cannot locate the proof oracle")
    if (caller / "unproved").exists():
        raise ValueError("a rejected proof installed an executable")
    receipts = []
    for mode in ("fast", "official"):
        text = run(*command, f"--mode={mode}", "-o", mode, oracle=oracle).stdout
        receipts.append(split_receipt(text))
        if receipts[-1]["mode"] != mode:
            raise ValueError(f"unexpected mode in the receipt: {receipts[-1]['mode']!r}")
        run(f"./{mode}", expected=42)
    for key in ("llvm_sha256", "revision_sha256", "certificate"):
        if receipts[0][key] != receipts[1][key]:
            raise ValueError(f"the receipts of the two modes differ in {key}")
    print("Fast and Official with an external oracle passed.")


def qualify(bundle, work, oracle=None):
    data = bundle / "share/vastitas"
    if platform.system() == "Darwin":
        check_macos_frontend(bundle / "libexec/vastitas")
    verify_openblas_inputs(data)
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
    def run(*args, expected=0, diagnostic=None, oracle=None, stdin=None):
        selected = {"VASTITAS_ORACLE_ROOT": str(oracle)} if oracle else {}
        proc = subprocess.run(args, cwd=caller, env=env | selected, capture_output=True,
                              input=stdin, encoding="utf-8", timeout=600)
        if proc.returncode != expected or diagnostic and diagnostic not in proc.stderr:
            raise ValueError(f"{args}: exit {proc.returncode}, expected {expected}\n{proc.stdout}\n{proc.stderr}")
        return proc

    (caller / "main.vast").write_text("fn main() -> Int { 42 }\n")
    shutil.copyfile(ROOT / "llvm/fixtures/BoxedProgram.vast", caller / "boxed.vast")
    shutil.copytree(ROOT / "examples/packages/numerical/gemm-coefficients", caller / "matrix")
    shutil.copyfile(ROOT / "tests/fixtures/lean_audit/id_prop.ndjson", caller / "proof.ndjson")
    run("vastitas", "audit-lean", "proof.ndjson")
    run("vastitas", "check", "boxed.vast")
    run("vastitas", "build", "boxed.vast", "-o", "boxed")
    run("./boxed", expected=84)
    run("vastitas", "check", "main.vast")
    check_bundled_libraries(data, caller, run)
    check_bundled_stdio(data, caller, run)
    if oracle:
        check_verification_modes(oracle, caller, run)
    with absent(data / "openblas"):
        for flags in ((), ("--llvm-preview",)):
            run("vastitas", "build", "main.vast", *flags, "-o", "pure")
            run("./pure", expected=42)
        run("vastitas", "build", "--manifest-path", "matrix/Vastitas.toml", "--llvm-preview",
            "-o", "pure", expected=1, diagnostic="OpenBLAS")
        run("./pure", expected=42)
    # Change the archive alone, after extraction verification and before the
    # first GEMM build. Each compiler must preserve the installed pure program.
    archive = data / "openblas/lib/libopenblas.a"
    with archive.open("ab") as stream:
        size = stream.tell()
        try:
            stream.write(b"changed after extraction")
            stream.flush()
            for flags in ((), ("--llvm-preview",)):
                run("vastitas", "build", "--manifest-path", "matrix/Vastitas.toml", *flags,
                    "-o", "pure", expected=1, diagnostic="bundled OpenBLAS component checksum mismatch")
                run("./pure", expected=42)
        finally:
            stream.truncate(size)
    for flags in ((), ("--llvm-preview",)):
        run("vastitas", "build", "--manifest-path", "matrix/Vastitas.toml", *flags, "-o", "matrix-program")
        run("./matrix-program")
    (caller / "invalid.vast").write_text("fn main() -> Int { false }\n")
    run("vastitas", "build", "invalid.vast", "-o", "pure", expected=1)
    run("./pure", expected=42)
    with absent(data / "lean-kernel/.lake/build/bin/vastitas-kernel"):
        run("vastitas", "check", "main.vast", expected=1, diagnostic="missing executable")
    print("Relocated check, nanoda audit, bundled libraries, StdIO, UTF-8, both pure and GEMM backends, and component rejection passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--installation", type=Path, required=True)
    parser.add_argument("--require-baseline", action="store_true",
                        help="require the release qualification host")
    parser.add_argument("--oracle", type=Path,
                        help="the built proof oracle of a checkout, for the verification modes")
    args = parser.parse_args()
    if args.require_baseline:
        check_baseline()
    with tempfile.TemporaryDirectory(prefix="vastitas-qualification-") as tmp:
        qualify(args.installation.resolve(strict=True), Path(tmp).resolve(),
                args.oracle and args.oracle.resolve(strict=True))


if __name__ == "__main__":
    main()
