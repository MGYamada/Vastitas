#!/usr/bin/env python3
"""Execute checked internal GEMM schedules through the module printer and OpenBLAS.

Also executes closed fixtures through the nominal resource-function checker.
Neither fixture entry point is a public source GEMM interface.
"""
if not __debug__:
    raise RuntimeError("verification requires Python assertions; remove -O / PYTHONOPTIMIZE")

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import itertools
import json
from pathlib import Path
import struct
import tempfile

from native_programs import ROOT, Toolchain, calls, run

STATEMENTS = "storage-native-fixture"
NOMINAL = "numerical-native-fixture"


def scalar_fixture(conjugate, inner=1, empty=False):
    steps = []
    def action(op, **fields):
        steps.append({"kind": "action", "action": {"op": op, **fields}})
    for owner, rows, columns, transposed in [(0, inner, 0 if empty else 1, True),
                                            (1, inner, 1, False), (2, 0 if empty else 1, 1, False)]:
        layout = dict(offset=0, rows=rows, columns=columns, leading=max(rows, 1), transposed=transposed)
        action("allocate", owner=owner, scalar="complex_f64", elements=rows * columns)
        action("borrow", name=owner+10, source={"kind": "owner", "name": owner}, layout=layout, access="write")
        if owner != 2:
            action("fill", loan=owner+10, value=dict(kind="complex_f64", real=0 if owner == 0 else 4607182418800017408,
                                                    imaginary=4607182418800017408 if owner == 0 else 0))
            action("release", loan=owner+10)
            action("borrow", name=owner+20, source={"kind": "owner", "name": owner}, layout=layout, access="read")
    action("gemm", left=20, right=21, output=12, conjugate_left=conjugate,
           conjugate_right=False, mode="overwrite", policy="native_fast")
    action("release", loan=12)
    output = dict(offset=0, rows=0 if empty else 1, columns=1, leading=1, transposed=False)
    action("borrow", name=22, source={"kind": "owner", "name": 2}, layout=output, access="read")
    if not empty:
        imaginary = (13830554455654793216 if conjugate else 4607182418800017408) if inner else 0
        action("expect", loan=22, row=0, column=0, value=dict(kind="complex_f64", real=0, imaginary=imaginary))
    for name in [20, 21, 22]: action("release", loan=name)
    for name in [0, 1, 2]: action("drop", owner=name)
    return {"statements": steps}


def orientation_fixture(precision, complex_scalar):
    """All N/T/R/C pairs, with rectangular padded views and scaled reuse."""
    left = [[1+2j, 3+5j, 7+11j], [13+17j, 19+23j, 29+31j]]
    right = [[37+41j, 43+47j], [53+59j, 61+67j], [71+73j, 79+83j]]
    scalar = ("complex_" if complex_scalar else "") + f"f{precision}"
    width = precision // 8 * (2 if complex_scalar else 1)
    fp, word = ("<f", "<I") if precision == 32 else ("<d", "<Q")
    alpha, beta = (2+3j, 1-1j) if complex_scalar else (2, 1)
    if not complex_scalar:
        left = [[x.real for x in row] for row in left]
        right = [[x.real for x in row] for row in right]
    steps = []

    def action(op, **fields):
        steps.append({"kind": "action", "action": {"op": op, **fields}})

    def literal(value):
        def bits(x):
            return struct.unpack(word, struct.pack(fp, x))[0]
        if complex_scalar:
            return dict(kind=scalar, real=bits(value.real), imaginary=bits(value.imag))
        return dict(kind=scalar, bits=bits(value))

    for case, (ta, tb, ca, cb) in enumerate(itertools.product([False, True], repeat=4)):
        base = 40 * case
        layouts = []
        for owner, (rows, columns, transpose) in enumerate([(2, 3, ta), (3, 2, tb), (2, 2, False)]):
            if transpose:
                rows, columns = columns, rows
            layout = dict(offset=width, rows=rows, columns=columns, leading=rows+2, transposed=transpose)
            layouts.append(layout)
            action("allocate", owner=base+owner, scalar=scalar, elements=1+(rows+2)*columns)
            action("borrow", name=base+10+owner, source=dict(kind="owner", name=base+owner),
                   layout=layout, access="write")
            if owner < 2:
                matrix = left if owner == 0 else right
                for i, row in enumerate(matrix):
                    for j, value in enumerate(row):
                        action("store", loan=base+10+owner, row=i, column=j, value=literal(value))
                action("release", loan=base+10+owner)
                action("borrow", name=base+20+owner, source=dict(kind="owner", name=base+owner),
                       layout=layout, access="read")
        request = dict(left=base+20, right=base+21, output=base+12, conjugate_left=ca,
                       conjugate_right=cb, mode="overwrite", policy="native_fast")
        action("gemm", **request)
        product = [[sum((a.conjugate() if ca else a) * (b.conjugate() if cb else b)
                        for a, b in zip(row, column)) for column in zip(*right)] for row in left]
        action("release", loan=base+12)
        action("borrow", name=base+22, source=dict(kind="owner", name=base+2), layout=layouts[2], access="read_write")
        for i, row in enumerate(product):
            for j, value in enumerate(row):
                action("expect", loan=base+22, row=i, column=j, value=literal(value))
        # Coefficients are not conjugated with the operands: (2+3i)P+(1-i)P.
        request.update(output=base+22, mode="accumulate",
                       alpha=dict(kind="literal", value=literal(alpha)),
                       beta=dict(kind="literal", value=literal(beta)))
        action("gemm", **request)
        for i, row in enumerate(product):
            for j, value in enumerate(row):
                action("expect", loan=base+22, row=i, column=j, value=literal((alpha+beta)*value))
        for name in [20, 21, 22]:
            action("release", loan=base+name)
        for owner in range(3):
            action("drop", owner=base+owner)
    return {"statements": steps}


def cached_packing_fixture(complex_scalar):
    """One explicit pack, two consumers; dependency bookkeeping fully erases."""
    scalar = "complex_f64" if complex_scalar else "f64"
    width = 16 if complex_scalar else 8
    bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
    value = dict(kind="complex_f64", real=bits(2.0), imaginary=bits(1.0)) if complex_scalar else dict(kind="f64", bits=bits(2.0))
    expected = dict(kind="complex_f64", real=bits(3.0), imaginary=bits(4.0)) if complex_scalar else dict(kind="f64", bits=bits(4.0))
    layout = dict(offset=0, rows=1, columns=1, leading=1, transposed=False)
    steps = []
    def action(op, **fields):
        steps.append({"kind": "action", "action": {"op": op, **fields}})
    for owner in range(3):
        action("allocate", owner=owner, scalar=scalar, elements=1)
    action("borrow", name=3, source=dict(kind="owner", name=0), layout=layout, access="write")
    action("fill", loan=3, value=value)
    action("release", loan=3)
    action("borrow", name=4, source=dict(kind="owner", name=0), layout=layout, access="read")
    action("borrow", name=5, source=dict(kind="owner", name=1), layout=layout, access="write")
    action("pack3", source=4, target=5, i=1, k=1, j=1)
    action("capture_dependency", name=6, source=4, target=5)
    action("release", loan=5)
    action("borrow", name=7, source=dict(kind="owner", name=1), layout=layout, access="read")
    action("borrow", name=8, source=dict(kind="owner", name=2), layout=layout, access="write")
    for _ in range(2):
        action("require_dependency", name=6)
        action("gemm", left=7, right=4, output=8, conjugate_left=False,
               conjugate_right=False, mode="overwrite", policy="native_fast")
    action("release", loan=8)
    action("borrow", name=9, source=dict(kind="owner", name=2), layout=layout, access="read")
    action("expect", loan=9, row=0, column=0, value=expected)
    for loan in [9, 7, 4]:
        action("release", loan=loan)
    for owner in range(3):
        action("drop", owner=owner)
    action("forget_dependency", name=6)
    return {"statements": steps}, [3, 3, 0, 3 * width, 4 * width, width]


def diagonal_fixture(precision, complex_scalar):
    """Actual raw lowering: no-BLAS adjoint and two compound scratch reuses."""
    scalar = ("complex_" if complex_scalar else "") + f"f{precision}"
    width = precision // 8 * (2 if complex_scalar else 1)
    def weight(x):
        # Gram coefficients are always encoded as binary64 integer values.
        return struct.unpack("<Q", struct.pack("<d", x))[0]
    def bits(x):
        return struct.unpack("<I", struct.pack("<f", x))[0] if precision == 32 else weight(x)
    def literal(real, imaginary=0):
        return (dict(kind=scalar, real=bits(real), imaginary=bits(imaginary))
                if complex_scalar else dict(kind=scalar, bits=bits(real)))
    layout = dict(offset=0, rows=1, columns=1, leading=1, transposed=False)
    diagonal = dict(uniform=True, entries=[weight(2)])
    steps = []
    def action(op, **fields):
        steps.append(dict(kind="action", action=dict(op=op, **fields)))
    for owner in range(4):
        action("allocate", owner=owner, scalar=scalar, elements=1)
    for owner in range(2):
        action("borrow", name=10+owner, source=dict(kind="owner", name=owner), layout=layout, access="write")
        action("fill", loan=10+owner, value=literal(0,1) if complex_scalar else literal(1 if owner==0 else 3))
        action("release", loan=10+owner)
        action("borrow", name=20+owner, source=dict(kind="owner", name=owner), layout=layout, access="read")
    action("borrow", name=13, source=dict(kind="owner", name=3), layout=layout, access="write")
    action("diagonal_adjoint", input=20, output=13, source=diagonal,
           target=dict(uniform=True, entries=[weight(3)]), conjugate=True, policy="native_fast")
    action("release", loan=13)
    action("borrow", name=23, source=dict(kind="owner", name=3), layout=layout, access="read_write")
    action("expect", loan=23,row=0,column=0,value=literal(0,-1.5) if complex_scalar else literal(1.5))
    for index in range(2):
        action("diagonal_pair", left=20,right=21,output=23,scratch=2,layout=layout,
               write_loan=30+index*3,read_loan=31+index*3,left_child=32+index*3,
               diagonal=diagonal,conjugate_left=True,conjugate_right=False,policy="native_fast")
        action("expect",loan=23,row=0,column=0,value=literal(2 if complex_scalar else 6))
    for loan in [23,21,20]:
        action("release",loan=loan)
    for owner in range(4):
        action("drop",owner=owner)
    return dict(statements=steps), [4,4,0,4*width,7*width,0]


def execute(tools, name, source, budget, emitted, failure=None):
    """Emit, check, link and run one schedule. The result is its first six counters."""
    path = tools.work / f"{name}.json"
    path.write_text(json.dumps(source))
    module = tools.emit(STATEMENTS, name, path)
    assert "borrow" not in module and "dependency" not in module, module
    for operation, count in emitted.items():
        assert calls(module, operation) == count, (name, operation, module)
    counters = tools.execute(name, budget, failure)[:6]
    assert counters[0] == counters[1] and counters[2] == 0, (name, counters)
    return counters


def products(tools, fixture):
    source = copy.deepcopy(fixture)
    counters = execute(tools, "products", source, 256, dict(gemm=4, fill=0))
    assert counters == [6, 6, 0, 256, 480, 0], counters
    yield f"checked GEMM products: allocations/frees/live/peak/written/copied={counters}"
    counters = execute(tools, "allocation-failure", source, 128, dict(gemm=4), "E_NATIVE_ALLOCATION")
    assert counters == [4, 4, 0, 128, 256, 0], counters
    yield f"checked GEMM allocation failure: allocations/frees/live/peak/written/copied={counters}"
    first = next(s["action"] for s in source["statements"] if s["action"]["op"] == "expect")
    first["value"]["bits"] = 0
    counters = execute(tools, "assertion-failure", source, 256, dict(gemm=4), "E_NATIVE_EXPECT")
    assert counters[5] == 0, counters
    yield f"checked GEMM assertion failure: allocations/frees/live/peak/written/copied={counters}"


def scalars(tools):
    for name, source in [("transpose", scalar_fixture(False)), ("conjugate-transpose", scalar_fixture(True)),
                         ("zero-inner", scalar_fixture(False, inner=0)), ("empty-output", scalar_fixture(False, empty=True))]:
        counters = execute(tools, name, source, 256, dict(gemm=1))
        assert counters[5] == 0, counters
        yield f"checked GEMM {name}: bits and cleanup passed"


def orientations(tools, precision, complex_scalar):
    kind = "complex" if complex_scalar else "real"
    width = precision // 8 * (2 if complex_scalar else 1)
    counters = execute(tools, f"orientation-{precision}-{kind}", orientation_fixture(precision, complex_scalar), 1024,
                       dict(gemm=32))
    assert counters[:3] == [48, 48, 0] and counters[4:] == [320 * width, 0], counters
    yield (f"checked GEMM {precision}-bit {kind} all 16 N/T/R/C pairs: rectangular bits, explicit coefficients, "
           "destination reuse and cleanup passed")


def nominal(tools, kind, peak):
    module = tools.emit(NOMINAL, f"nominal-{kind}", kind)
    assert calls(module, "gemm") == 1, module
    counters = tools.execute(f"nominal-{kind}", 1024)[:6]
    assert counters == [3, 3, 0, peak, peak, 0], counters
    yield f"nominal {kind} product: checked objects/bases, exact bits and destination reuse passed"


def packing(tools, complex_scalar):
    kind = "complex" if complex_scalar else "real"
    source, expected = cached_packing_fixture(complex_scalar)
    counters = execute(tools, f"packing-{kind}", source, 256, dict(pack3=1, gemm=2))
    assert counters == expected, counters
    yield f"cached packing {kind}: allocations/frees/live/peak/written/copied={counters}"


def diagonals(tools, precision, complex_scalar):
    name = f"{precision}-{'complex' if complex_scalar else 'real'}"
    source, expected = diagonal_fixture(precision, complex_scalar)
    counters = execute(tools, f"diagonal-{name}", source, 256,
                       dict(diagonal_adjoint=1, diagonal_pair=2, diagonal_scale=0, copy=0, pack3=0))
    assert counters == expected, counters
    for field, value in [("write_loan", 20), ("scratch", 0), ("diagonal", dict(uniform=True, entries=[0]))]:
        bad = copy.deepcopy(source)
        next(step["action"] for step in bad["statements"] if step["action"]["op"] == "diagonal_pair")[field] = value
        path = tools.work / f"rejected-diagonal-{name}-{field}.json"
        path.write_text(json.dumps(bad))
        tools.reject(STATEMENTS, path.stem, path)
    yield f"diagonal {name}: allocations/frees/live/peak/written/copied={counters}"


def rejections(tools, fixture):
    """No module comes from an initialization, mode, policy or alias failure."""
    first_gemm = next(i for i, s in enumerate(fixture["statements"]) if s["action"]["op"] == "gemm")
    for name, value in [("mode", "accumulate"), ("policy", "exact"),
                        ("left", 12), ("output", 20), ("conjugate_left", 2)]:
        source = copy.deepcopy(fixture)
        source["statements"][first_gemm]["action"][name] = value
        path = tools.work / f"rejected-{name}.json"
        path.write_text(json.dumps(source))
        tools.reject(STATEMENTS, path.stem, path)
    yield "rejected schedules: no module for a forged mode, policy, operand or conjugation"


def check(prefix):
    run(["lake", "-d", "lean-kernel", "build", STATEMENTS, NOMINAL])
    fixture = json.loads((ROOT / "tests/fixtures/storage-gemm.json").read_text())
    representations = list(itertools.product((32, 64), (False, True)))
    with tempfile.TemporaryDirectory(prefix="vastitas-checked-gemm-") as directory:
        tools = Toolchain(Path(directory), openblas=prefix.resolve())
        with ThreadPoolExecutor(4) as pool:
            tests = [pool.submit(lambda test, args: list(test(tools, *args)), test, args) for test, args in [
                (products, [fixture]), (scalars, []), *((orientations, r) for r in representations),
                (nominal, ["real", 128]), (nominal, ["complex", 256]), (packing, [False]), (packing, [True]),
                *((diagonals, r) for r in representations), (rejections, [fixture])]]
            for test in tests:
                print(*test.result(), sep="\n")
    print("Checked raw and nominal GEMM schedules passed; public source integration remains separate.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, required=True)
    check(parser.parse_args().prefix)
