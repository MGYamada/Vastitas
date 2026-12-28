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
CELLS = """    let seed: F32<RR> = value { 1.5 };
    allocate data: F32<CC>[2];
    borrow output = write(data, layout(0, 2, 1, 2, false));
    fill(output, complex(seed, seed));
    release(output);
    borrow both = read_write(data, layout(0, 2, 1, 2, false));
    let z: F32<CC> = load(both, 1, 0);
    if true {
        store(both, 0, 0, z);
    } else {
        fill(both, z);
    }
    release(both);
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
    ("cells", CELLS, ["new", "allocate", "fill-value", "load", "store-value", "drop"], None),
    ("cells-guard", CELLS.replace("    drop(data);", OUTSIDE + "    drop(data);"),
     ["new", "allocate", "fill-value", "load", "store-value", "allocate", "fill"], GUARD_LINE),
    ("shape", SHAPED, ["new", *BUFFER], None),
    ("nested", STATIC + SHAPED, ["new", *BUFFER, *BUFFER], None),
    ("negative", STATIC + NEGATIVE, ["new", *BUFFER], EXTENT_LINE),
    ("outside", STATIC + OUTSIDE, ["new", *BUFFER, "allocate", "fill"], GUARD_LINE),
]


def instrument(work):
    """Redirect only the observed calls in a copy of the staged runtime."""
    wrapper = work / "test-linker"
    wrapper.write_text(f'''#!{sys.executable}
import os, subprocess, sys
from pathlib import Path
sys.path.insert(0, {str(ROOT / "scripts")!r})
from native_programs import CC, NATIVE, ROOT

args = sys.argv[1:]
index, = [i for i, arg in enumerate(args) if Path(arg).name == "runtime.o"]
runtime = Path(args[index]).with_suffix(".ll")
symbols = ["vq_storage_new", "vq_storage_allocate", "vq_storage_fill", "vq_storage_exchange",
           "vq_storage_drop", "vstorage_delete"]
module = runtime.read_text()
for name in symbols:
    assert module.count("@" + name + "(") == 1, name
    module = module.replace("@" + name + "(", "@original_" + name + "(")
ir, obj = runtime.parent / "observed.ll", runtime.parent / "observed.o"
ir.write_text(module)
subprocess.run([ROOT / "target/lake/release/vastitas-llvm", "emit-runtime", ir, ir, obj], check=True)
args[index:index+1] = ["-std=c11", str(NATIVE / "test_failures.c"), str(obj)]
os.execvp(CC[0], [*CC, *args])
''')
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
