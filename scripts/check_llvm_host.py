"""Check the Lake compiler and kernel together before native measurements."""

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


def check(work):
    if sys.platform == "darwin":
        check_macos_frontend(FRONTEND)
    # One independently selected kernel. Ordinary check must need no PATH.
    env = dict(os.environ, VASTITAS_KERNEL=str(KERNEL))
    manifest = work / "Vastitas.toml"
    for name in ("Vastitas.toml", "main.vast"):
        (work / name).write_bytes((ROOT / "tests/fixtures/llvm-cli" / name).read_bytes())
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
obj, = [pathlib.Path(s) for s in sys.argv[1:] if pathlib.Path(s).name == "program.o"]
for suffix in (".ll", ".o"):
    shutil.copyfile(obj.with_suffix(suffix), pathlib.Path(__file__).with_suffix(suffix))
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
    if not preview.stdout or preview.stdout != linker.with_suffix(".ll").read_bytes():
        raise ValueError("checked LLVM differs from the public object handoff")
    with linker.with_suffix(".o").open("rb") as obj:
        if obj.read(4) not in (b"\x7fELF", b"\xcf\xfa\xed\xfe"):
            raise ValueError("expected an ELF or Mach-O object")
    result = run([program], env, status=42)
    if result.stdout or result.stderr:
        raise ValueError("unexpected executable output")
    print(f"Checked LLVM handoff on {triple}, preserved input hard link, program returned 42")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vastitas LLVM host ") as directory:
        check(Path(directory))
