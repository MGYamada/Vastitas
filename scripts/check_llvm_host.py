"""Check the Lake compiler and kernel together before native measurements."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FRONTEND = ROOT / "target/lake/release/vastitas"
KERNEL = ROOT / "lean-kernel/.lake/build/bin/vastitas-kernel"


def check_spawn_imports(load_commands, imports):
    target = re.search(r"^\s*minos\s+(\d+)\.", load_commands, re.M)
    if not target:
        raise ValueError("missing macOS deployment target")
    if int(target[1]) < 26:
        symbols = set(re.findall(r"\b_posix_spawn_file_actions_addchdir(?:_np)?\b", imports))
        if symbols != {"_posix_spawn_file_actions_addchdir_np"}:
            raise ValueError(f"incompatible spawn imports for macOS {target[1]}: {symbols}")


def check_macos_frontend(frontend):
    check_spawn_imports(subprocess.check_output(["otool", "-l", frontend], text=True),
                        subprocess.check_output(["nm", "-m", "-u", frontend], text=True))


def run(args, env, *, status=0):
    result = subprocess.run(args, env=env, cwd=ROOT, capture_output=True, timeout=90)
    if result.returncode != status:
        raise RuntimeError(f"{args!r} exited {result.returncode}: {result.stderr[-2000:]!r}")
    return result


def check(work, runtime=False):
    if sys.platform == "darwin":
        check_macos_frontend(FRONTEND)
    # One independently selected kernel. Ordinary check must need no PATH.
    env = dict(os.environ, VASTITAS_KERNEL=str(KERNEL))
    manifest = work / "Vastitas.toml"
    for name in ("Vastitas.toml", "main.vast"):
        (work / name).write_bytes((ROOT / "tests/fixtures/llvm-cli" / name).read_bytes())
    if runtime:
        # A literal-only main needs no runtime. Keep the arithmetic of a
        # branch live through the handoff for the separate object check.
        (work / "main.vast").write_text("fn not(b: Bool) -> Bool { !b }\n"
                                        "fn main() -> Int { if not(true) { 0 } else { 40 + 2 } }\n")
    package = ["--manifest-path", manifest]
    run([FRONTEND, "check", *package], dict(env, PATH=""))
    program = work / "answer"
    program.hardlink_to(manifest)
    before = manifest.read_bytes()
    failed = run([FRONTEND, "build", *package, "-o", program], env, status=1)
    if (b"E_OUTPUT:" not in failed.stderr or failed.stdout or not program.samefile(manifest)
            or manifest.read_bytes() != before):
        raise ValueError("the compiler failed to protect the input manifest")
    program.unlink()

    # Observe the native target chosen by the compiler and the bytes arriving
    # at the linker. Forward argv and stdin unchanged to the real tools.
    probe = work / "observe-kernel"
    probe.write_text("""#!/usr/bin/env python3
import json, os, pathlib, sys
pathlib.Path(__file__).with_name("action.json").write_text(json.dumps(sys.argv[1:]))
os.execv(os.environ["PROBE_KERNEL"], [os.environ["PROBE_KERNEL"], *sys.argv[1:]])
""")
    probe.chmod(0o700)
    linker = work / "observe-link"
    linker.write_text("""#!/usr/bin/env python3
import os, pathlib, shutil, sys
for arg in sys.argv[1:]:
    obj = pathlib.Path(arg)
    name = obj.name
    if name not in ("program.o", "runtime.o"):
        continue
    for suffix in (".ll", ".o"):
        shutil.copyfile(obj.with_suffix(suffix), pathlib.Path(__file__).with_name(name).with_suffix(suffix))
os.execvp("cc", ["cc", *sys.argv[1:]])
""")
    linker.chmod(0o700)
    run([FRONTEND, "build", *package, "--native-cc", linker, "-o", program],
        dict(env, VASTITAS_KERNEL=str(probe), PROBE_KERNEL=str(KERNEL)))
    action, triple, layout = json.loads((work / "action.json").read_text())
    if action != "llvm-build" or not triple or not layout:
        raise ValueError("expected one targeted llvm-build")
    preview = run([FRONTEND, "check", *package, "--llvm-preview", "--target-triple", triple,
                   "--data-layout", layout], dict(env, PATH=""))
    if not preview.stdout or preview.stdout != (work / "program.ll").read_bytes():
        raise ValueError("checked LLVM differs from the public object handoff")
    with (work / "program.o").open("rb") as obj:
        if obj.read(4) not in (b"\x7fELF", b"\xcf\xfa\xed\xfe"):
            raise ValueError("expected an ELF or Mach-O object")
    if runtime:
        check_runtime(work, env, triple, layout)
    elif (work / "runtime.ll").exists():
        raise ValueError("the literal program linked a runtime")
    result = run([program], env, status=42)
    if result.stdout or result.stderr:
        raise ValueError("unexpected executable output")
    print(f"Checked LLVM handoff on {triple}, preserved input hard link, program returned 42")


def check_runtime(work, env, triple, layout):
    # Recreate this runtime separately from its component list and compare
    # every byte. Even one changed byte of otherwise valid IR must fail.
    expected = work / "authorized.ll"
    run(["lake", "env", "lean", "--run", "scripts/emit_runtime.lean", triple, layout, expected, "exact"], env)
    handoff = work / "runtime.ll"
    original = handoff.read_bytes()
    if expected.read_bytes() != original or b"@vastitas_int_add_v1" not in original:
        raise ValueError("unexpected runtime module at link")
    emit = [FRONTEND.with_name("vastitas-llvm"), "emit-runtime", expected, handoff]
    obj = work / "again.o"
    run([*emit, obj], env)
    if obj.read_bytes() != (work / "runtime.o").read_bytes():
        raise ValueError("the staged object differs from the authorized runtime")
    changed = original.replace(b"@vastitas_int_add_v1", b"@vastitas_int_add_v2", 1)
    for data in (changed, original[:-1], original + b" ", b" " + original[1:]):
        handoff.write_bytes(data)
        output = work / "unauthorized.o"
        refused = run([*emit, output], env, status=1)
        if b"complete LLVM byte comparison failed" not in refused.stderr or output.exists():
            raise ValueError("incorrect handling of a changed runtime handoff")
    print("Reproduced the runtime module and object and refused all four changed handoffs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--runtime", action="store_true", help="also test the object of a runtime-bearing program")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vastitas LLVM host ") as directory:
        check(Path(directory))
    if options.runtime:
        subprocess.run(["lake", "build", "+cli.Runtime.Header"], cwd=ROOT, check=True)
        with tempfile.TemporaryDirectory(prefix="vastitas runtime ") as directory:
            check(Path(directory), True)
