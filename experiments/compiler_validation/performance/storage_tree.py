"""One rank-three contraction tree program and its plain-C equivalent (#753).

The tree is `T[i,k,j] A[k,a] B[j,b] -> C[i,a,b]` of the contraction-tree
experiment: pack3 `[i | k,j] -> [i,j | k]` into scratch, an overwriting GEMM
with A into middle `[i,j | a]`, regroup3 `[i,j | a] -> [i,a | j]` into the same
scratch, and an overwriting GEMM with B into C. The layouts, sentinels, fills,
patches and exact anchors are those of `experiments/contraction_trees/cases.py`.
A program allocates the six buffers once, initializes them and then runs the
whole tree `calls` times on the same buffers. Every run overwrites the scratch,
middle and output footprints, so the three anchors that the program checks
with `expect`, and the C program compares before it exits, are the same for
every number of runs.
"""
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
CASES = "experiments/contraction_trees/cases.py"
PROFILES = "examples/packages/numerical/contraction-tree/src/profiles/mod.vast"
C_PROGRAM = "experiments/compiler_validation/performance/StorageTree.c"
SOURCES = ("experiments/compiler_validation/performance/storage_tree.py", C_PROGRAM, CASES, PROFILES)
KINDS = {"F64<RR>": 0, "F64<CC>": 1}
NAMES = ("original", "matrix_a", "matrix_b", "scratch", "middle", "result")

_spec = importlib.util.spec_from_file_location("tree_cases", ROOT / CASES)
cases = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(cases)


def case(kind, dims):
    i, k, j, a, b = dims
    # Padded layouts: every view has a leading dimension above its rows and a nonzero offset.
    return dict(i=i, k=k, j=j, a=a, b=b, scalar=KINDS[kind], pad=1)


def multiply_adds(dims):
    """Scalar multiply-adds of one tree: both GEMMs."""
    i, k, j, a, b = dims
    return i * j * k * a + i * a * j * b


def tree(r, v):
    """The statements of the r-th whole tree on the prepared buffers."""
    return [
        f"borrow output_{r} = write(result, {v[5]});",
        f"tensor t_{r} = view3(loan_original, bu, bvd, bwd, axes(0,1,2), 1);",
        f"tensor right_a_{r} = view2(loan_matrix_a, bv, bad);",
        f"tensor right_b_{r} = view2(loan_matrix_b, bw, bbd);",
        f"tensor c_{r} = view3(output_{r}, bu, bad, bbd, axes(0,1,2), 2);",
        f"contract_tree(c_{r}, NativeFast) {{",
        f"occurrence t{r} = t_{r}; occurrence a{r} = right_a_{r}; occurrence b{r} = right_b_{r};",
        f"edge ev{r} = (t{r}[1], a{r}[0]); edge ew{r} = (t{r}[2], b{r}[0]);",
        f"boundary(t{r}[0], a{r}[1], b{r}[1]); plan {{",
        f"borrow packed_write_{r} = write(scratch, {v[3]});",
        f"tensor first_pack_{r} = view3(packed_write_{r}, bu, bvd, bwd, axes(0,2,1), 2);",
        f"regroup(t{r}, first_pack_{r}); release(packed_write_{r});",
        f"borrow packed_read_{r} = read(scratch, {v[3]});",
        f"tensor first_read_{r} = view3(packed_read_{r}, bu, bvd, bwd, axes(0,2,1), 2); "
        f"rebind(t{r}, first_read_{r});",
        f"borrow middle_write_{r} = write(middle, {v[4]});",
        f"tensor intermediate_{r} = view3(middle_write_{r}, bu, bwd, bad, axes(0,1,2), 2);",
        f"join ta{r} = (ev{r}, t{r}, a{r}, intermediate_{r}); release(middle_write_{r}); release(packed_read_{r});",
        f"borrow middle_read_{r} = read(middle, {v[4]});",
        f"tensor intermediate_read_{r} = view3(middle_read_{r}, bu, bwd, bad, axes(0,1,2), 2); "
        f"rebind(ta{r}, intermediate_read_{r});",
        f"borrow repacked_write_{r} = write(scratch, {v[6]});",
        f"tensor second_pack_{r} = view3(repacked_write_{r}, bu, bwd, bad, axes(0,2,1), 2);",
        f"regroup(ta{r}, second_pack_{r}); release(repacked_write_{r}); release(middle_read_{r});",
        f"borrow repacked_read_{r} = read(scratch, {v[6]});",
        f"tensor second_read_{r} = view3(repacked_read_{r}, bu, bwd, bad, axes(0,2,1), 2); "
        f"rebind(ta{r}, second_read_{r});",
        f"join done{r} = (ew{r}, ta{r}, b{r}, c_{r}); release(repacked_read_{r}); }} }}",
        f"release(output_{r});",
    ]


def source(kind, dims, calls):
    c = case(kind, dims)
    s, scalar = cases.spec(c), c["scalar"]
    profile = "ComplexSmooth" if scalar else "RealSmooth"
    lines = []
    for name, axis in zip("uvwab", "ikjab"):
        lines += [f"space {name} = linear(profiles::{profile}, {c[axis]}); basis b{name} = basis({name});"]
    for name in "vwab":
        lines += [f"space {name}d = dual({name}); basis b{name}d = derived(b{name}, {name}d);"]
    for n, name in enumerate(NAMES):
        count = s["elements"][n]
        lines += [f"allocate {name}: {kind}[{count}];",
                  f"borrow all_{name} = write({name}, layout(0, {count}, 1, {count}, false));",
                  f"fill(all_{name}, {cases.literal(s['sentinel'], scalar)});", f"release(all_{name});"]
        if n < 3:
            lines += [f"borrow init_{name} = write({name}, {cases.layout(s['layouts'][n])});",
                      f"fill(init_{name}, {cases.literal(s['values'][n], scalar)});"]
            lines += [f"store(init_{name}, {r}, {col}, {cases.literal(value, scalar)});"
                      for r, col, value in s["patches"][n]]
            lines += [f"release(init_{name});"]
    for n, name in enumerate(NAMES[:3]):
        lines += [f"borrow loan_{name} = read({name}, {cases.layout(s['layouts'][n])});"]
    v = [cases.layout(x) for x in s["layouts"]]
    for r in range(calls):
        lines += tree(r, v)
    lines += [f"borrow checked = read(result, {v[5]});"]
    for row, col in cases.anchors(c, s):
        value = cases.product(c, s, row, col)
        lines += [f"expect(checked, {row}, {col}, {cases.literal((value.real, value.imag), scalar)});"]
    lines += ["release(checked); release(loan_matrix_b); release(loan_matrix_a); release(loan_original);",
              "drop(result); drop(middle); drop(scratch); drop(matrix_b); drop(matrix_a); drop(original);"]
    body = "\n    ".join(lines)
    return f"mod profiles;\n\nresource fn main() -> Int {{\n    {body}\n    value {{ 0 }}\n}}\n"


def package(directory, kind, dims, calls):
    directory = Path(directory)
    (directory / "profiles").mkdir(parents=True)
    (directory / "Vastitas.toml").write_text('[package]\nname = "tree_timing"\nversion = "0.1.0"\n'
                                             'edition = "2026"\nroot = "main.vast"\n')
    (directory / "profiles/mod.vast").write_text((ROOT / PROFILES).read_text())
    (directory / "main.vast").write_text(source(kind, dims, calls))
    return directory / "Vastitas.toml"


def c_header(kind, dims, calls):
    return ("/* Generated by storage_tree.py from the values of the Vastitas program. */\n"
            "#include <stdint.h>\n"
            "typedef struct { uint64_t offset, rows, columns, leading; unsigned transposed; } PlainLayout;\n"
            + cases.c_header(case(kind, dims), "PlainLayout") + f"#define CASE_CALLS {calls}\n")


def call_sites(kind, dims, calls):
    """The runtime calls that the checked module must make, and no copy."""
    return {"vq_storage_allocate": 6, "vq_storage_gemm": 2 * calls, "vq_storage_pack3": calls,
            "vq_storage_regroup3": calls, "vq_storage_copy": 0}


def declared(kind, dims):
    """The storage effects that the checked program declares, before any run."""
    i, k, j, a, b = dims
    width = 16 if KINDS[kind] else 8
    s = cases.spec(case(kind, dims))
    return {"allocations": 6, "allocated_bytes": width * sum(s["elements"]), "copied_bytes": 0,
            "packed_bytes_per_call": width * (i * k * j + i * j * a),
            "source": "the checked module: six allocations, no copy, and per tree one pack3 of T and one "
                      "regroup3 of the middle into the same scratch; packing inside OpenBLAS is not counted"}
