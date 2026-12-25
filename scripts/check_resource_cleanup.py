#!/usr/bin/env python3
"""Execute exact public generated cleanup with test-only native fault injection.

This checks failure semantics, not native refinement or performance. The normal
public check/build/run precedes the copied runtime's fault-injection executions.
"""
if not __debug__:
    raise RuntimeError("verification requires Python assertions; remove -O / PYTHONOPTIMIZE")

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

# The wire schema epoch (#533), read from the kernel's `currentProtocol`: the
# one protocol that the frontend writes and the kernel accepts.
from kernel_protocol import CURRENT_PROTOCOL

ROOT = Path(__file__).resolve().parents[1]


class Runner:
    """Standalone test runner: the no-mathlib checkout excludes experiments."""

    def __init__(self, env):
        self.env = env

    def run(self, args, *, cwd=ROOT, env=None, input=None, required=True):
        command = [str(arg) for arg in args]
        result = subprocess.run(command, cwd=cwd, env=self.env if env is None else env,
                                input=input, text=True, capture_output=True, timeout=120)
        observation = dict(command=command, returncode=result.returncode,
                           stdout=result.stdout, stderr=result.stderr)
        if required and result.returncode:
            raise RuntimeError(observation)
        return observation


def capture_wire(runner, frontend, package):
    """Capture real frontend output with a rejecting adapter, then check it."""
    capture, wire = package / "capture.py", package / "wire.json"
    capture.write_text(f'''#!{sys.executable}
import json, pathlib, sys
pathlib.Path({str(wire)!r}).write_text(sys.stdin.read())
print(json.dumps({{"version":{CURRENT_PROTOCOL},"ok":False,"diagnostics":[{{"code":"E_CAPTURED","message":"capture only"}}]}}))
sys.exit(1)
''')
    capture.chmod(0o755)
    result = runner.run([frontend, "check", "--manifest-path", package / "Vastitas.toml"],
                        env=dict(runner.env, VASTITAS_KERNEL=str(capture)), required=False)
    assert result["returncode"] == 1 and "E_CAPTURED" in result["stderr"], result
    assert json.loads(wire.read_text())["version"] == CURRENT_PROTOCOL
    return wire.read_text()

STATIC = """    allocate data: F64<RR>[1];
    borrow output = write(data, layout(0, 1, 1, 1, false));
    fill(output, f64_bits(4607182418800017408));
    release(output);
    drop(data);
"""
SHAPED = """    let n: Nat = value { 2 + 1 };
    runtime_allocate dynamic: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_borrow target = write(dynamic);
    runtime_fill(target, f64_bits(4607182418800017408));
    runtime_release(target);
    runtime_drop(dynamic);
"""
# Only the run knows that this extent is negative, and that this cell lies
# outside the matrix. The program stops there and releases what it holds.
NEGATIVE = """    let n: Int = value { 1 - 2 };
    runtime_allocate dynamic: F64<RR>[n] runtime_layout(n, 1, n, false);
    runtime_drop(dynamic);
"""
OUTSIDE = SHAPED.replace("    runtime_drop(dynamic);\n", """    runtime_borrow source = read(dynamic);
    runtime_expect(source, 3, 0, f64_bits(4607182418800017408));
    runtime_release(source);
    runtime_drop(dynamic);
""")
EXTENT_LINE = "E_RUNTIME_EXTENT: extent is negative or exceeds the signed native size range"
GUARD_LINE = "E_RUNTIME_GUARD: extent, layout or shape preflight failed"
BUFFER = ["allocate", "fill", "drop"]
# Each program with the storage calls of its run and the line of its refusal.
PROGRAMS = [
    ("static", STATIC, ["new", *BUFFER], None),
    ("shape", SHAPED, ["new", *BUFFER], None),
    ("nested", STATIC + SHAPED, ["new", *BUFFER, *BUFFER], None),
    ("negative", STATIC + NEGATIVE, ["new", *BUFFER], EXTENT_LINE),
    ("outside", STATIC + OUTSIDE, ["new", *BUFFER, "allocate", "fill"], GUARD_LINE),
]


def once(source, before, after):
    if source.count(before) != 1:
        raise ValueError("unexpected native fault-injection site: " + before)
    return source.replace(before, after)


def instrument(work):
    """Supply instrumented copies of the real runtime at the LLVM host link."""
    native = ROOT / "lean-kernel/native"
    adapter = ROOT / "llvm/runtime"
    body = (adapter / "storage.c").read_text()
    # The call with the number FAIL_AT fails. The calls count from one.
    body = """#include <stdio.h>
#include <stdlib.h>
static int fails(const char *operation) {
    static int calls;
    fprintf(stderr, "%s\\n", operation);
    return ++calls == atoi(getenv("FAIL_AT"));
}
""" + body
    for operation, original, failure in [
        ("new", "    VStorageArena *arena = vstorage_new(", "NULL"),
        ("allocate", "    return checked(vstorage_allocate(", "1"),
        ("fill", "    return checked(vstorage_fill(", "1"),
        ("drop", "    return checked(vstorage_drop(", "1"),
    ]:
        body = once(body, original,
                    f'    if (fails("{operation}")) return {failure};\n' + original)
    (work / "calls.c").write_text(body)
    storage = (native / "storage.c").read_text()
    storage = once(storage, "    vstorage_close(arena);", r'''    vstorage_close(arena);
    if (vstorage_stats(arena).live_bytes != 0) abort();
    fprintf(stderr, "delete\n");''')
    (work / "arena.c").write_text('#include <stdio.h>\n' + storage)
    # Only the test link substitutes the runtime. Keep the checked object
    # and all other arguments in the same order as the production link.
    args = ["-std=c11", "-I", str(native), "-I", str(adapter), str(work / "calls.c"),
            str(work / "arena.c"), str(native / "diagonal.c"), "-lm"]
    wrapper = work / "test-linker"
    wrapper.write_text(f"""#!{sys.executable}
import os, sys
from pathlib import Path
args = sys.argv[1:]
index, = [i for i, a in enumerate(args) if Path(a).name == 'libvastitas_llvm_storage.a']
args[index:index+1] = {args!r}
cc = os.environ.get("CC", "cc")
os.execvp(cc, [cc, *args])
""")
    wrapper.chmod(0o755)
    return wrapper


def main():
    frontend = ROOT / "target/lake/release/vastitas"
    kernel = ROOT / "lean-kernel/.lake/build/bin/vastitas-kernel"
    runner = Runner(dict(os.environ, VASTITAS_KERNEL=str(kernel)))
    with tempfile.TemporaryDirectory(prefix="vastitas-resource-cleanup-") as directory:
        work = Path(directory)
        executions = 0
        for name, body, operations, refusal in PROGRAMS:
            package = work / name
            package.mkdir()
            manifest = package / "Vastitas.toml"
            manifest.write_text('[package]\nedition = "2026"\nname = "cleanup"\nversion = "0.1.0"\nroot = "main.vast"\n')
            (package / "main.vast").write_text("resource fn main() -> Int {\n" + body + "    value { 42 }\n}\n")
            wire = capture_wire(runner, frontend, package)
            checked = json.loads(runner.run([kernel, "check-entry"], input=wire)["stdout"])
            assert checked["ok"] and "lean_source" not in checked
            runner.run([frontend, "check", "--manifest-path", manifest])
            binary = package / "program"
            build = [frontend, "build", "--manifest-path", manifest, "-o", binary]
            runner.run(build)
            status, lines = (1, [refusal]) if refusal else (42, [])
            canonical = runner.run([binary], required=False)
            assert canonical["returncode"] == status and not canonical["stdout"], canonical
            assert canonical["stderr"].splitlines() == lines, canonical
            runner.run([*build, "--native-cc", instrument(work)])
            for fail_at in range(len(operations) + 1):
                observed = runner.run([binary], env=dict(runner.env, FAIL_AT=str(fail_at)), required=False)
                calls = operations[:fail_at] if fail_at else operations + lines
                expected = calls + ([] if fail_at == 1 else ["delete"])
                assert observed["stderr"].splitlines() == expected, observed
                assert not observed["stdout"] and observed["returncode"] == (1 if fail_at else status), observed
                executions += 1
        refusals = sum(refusal is not None for *_, refusal in PROGRAMS)
        print(f"LLVM storage cleanup passed {executions} executions of {len(PROGRAMS)} programs, "
              f"{refusals} of which stop at a run-time test")


if __name__ == "__main__":
    main()
