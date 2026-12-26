#!/usr/bin/env python3
"""Check the object handoff of the LLVM adapter: `vastitas-llvm` compiles the
bytes that it compared, or creates no object."""
import argparse
from pathlib import Path
import platform
import subprocess
import tempfile

BODY = "entry:\n  ret i32 37"
SELF_LOOP = "entry:\n  br label %join\njoin:\n  %a = phi i32 [ 2, %join ]\n  ret i32 %a"


def module(triple, layout, body=BODY):
    return (f'target datalayout = "{layout}"\ntarget triple = "{triple}"\n\n'
            f"define i32 @main() {{\n{body}\n}}\n").encode()


def rejections(triple, layout):
    """The authorized bytes, the bytes in the file (None for no file) and the diagnostic."""
    good = module(triple, layout)
    changed = "complete LLVM byte comparison failed"
    yield "last byte", good, good[:-1] + b" ", changed
    yield "first byte", good, b" " + good[1:], changed
    yield "truncated", good, good[:-1], changed
    yield "empty", good, b"", changed
    yield "one byte longer", good, good + b"\n", changed
    yield "much longer", good, good.ljust(4 * 1024 * 1024), changed
    yield "NUL", b"\0", b"\0", "NUL in LLVM handoff"
    yield "NUL at the end", good + b"\0", good + b"\0", "NUL in LLVM handoff"
    yield "missing file", good, None, "cannot read LLVM handoff"
    for name, text, diagnostic in [
        ("syntax", b"invalid IR\n", "expected top-level entity"),
        ("target", module("unknown-unknown-unknown", layout), "module target does not equal selected target"),
        ("longer target", module(triple + "x", layout), "module target does not equal selected target"),
        ("no target", module("", layout), "module target does not equal selected target"),
        ("layout", module(triple, "e-p:32:32"), "module layout does not equal selected layout"),
        ("SSA", module(triple, layout, SELF_LOOP), "PHI node entries do not match predecessors"),
    ]:
        yield name, text, text, diagnostic


def dynamic_libraries(program):
    command = ["otool", "-L"] if platform.system() == "Darwin" else ["ldd"]
    lines = subprocess.check_output([*command, program], text=True).splitlines()
    return [line.split()[0] for line in lines[1:] if line.strip()] if command[0] == "otool" else [
        line.split()[0] for line in lines if line.strip()]


def check(backend, work):
    def run(*arguments):
        return subprocess.run([backend, *arguments], cwd=work, capture_output=True, text=True, timeout=60)

    def emit(expected, disk):
        (work / "expected.ll").write_bytes(expected)
        (work / "readback.ll").unlink(missing_ok=True)
        if disk is not None:
            (work / "readback.ll").write_bytes(disk)
        return run("emit", "expected.ll", "readback.ll", "status.o")

    linked = [name for name in dynamic_libraries(backend) if "llvm" in Path(name).name.lower()]
    if linked:
        raise ValueError(f"the backend loads LLVM at run time: {linked}")
    described = run("describe")
    fields = dict(line.split("=", 1) for line in described.stdout.splitlines())
    if described.returncode or fields["llvm"] != "23.1.4":
        raise ValueError(f"unexpected description: {described}")
    triple, layout = fields["triple"], fields["layout"]
    count = 0
    for name, expected, disk, diagnostic in rejections(triple, layout):
        result = emit(expected, disk)
        if result.returncode != 1 or not result.stderr.startswith("E_LLVM_QUALIFICATION: ") \
                or diagnostic not in result.stderr or (work / "status.o").exists():
            raise ValueError(f"{name}: {result}")
        count += 1
    good = module(triple, layout)
    result = emit(good, good)
    if result.returncode or result.stderr:
        raise ValueError(f"accepted module: {result}")
    first = (work / "status.o").read_bytes()
    subprocess.run(["cc", "status.o", "-o", "status"], cwd=work, check=True, timeout=60)
    status = subprocess.run([work / "status"], timeout=60).returncode
    if status != 37:
        raise ValueError(f"the linked object returned {status}")
    # An object never replaces an existing file, and every run gives the same bytes.
    (work / "status.o").write_bytes(b"reserved")
    result = emit(good, good)
    if result.returncode != 1 or "cannot create LLVM object" not in result.stderr \
            or (work / "status.o").read_bytes() != b"reserved":
        raise ValueError(f"existing object: {result}")
    (work / "status.o").unlink()
    if emit(good, good).returncode or (work / "status.o").read_bytes() != first:
        raise ValueError("two runs gave different objects")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vastitas-llvm-handoff-") as directory:
        count = check(args.backend.resolve(strict=True), Path(directory))
    print(f"LLVM handoff: {count} rejections, one accepted module and an existing object checked")


if __name__ == "__main__":
    main()
