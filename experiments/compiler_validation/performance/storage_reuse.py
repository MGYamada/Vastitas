"""One destination-and-scratch reuse program and its plain-C equivalent (#753).

The program allocates a padded source, a dense scratch and a padded
destination once, fills the source with a constant and three patched cells,
and initializes the scratch once. Each call is the resource function `stage`,
which copies the source into the scratch and the scratch into the destination
through the loans that `main` passes to it. No call allocates, frees or
borrows from an owner, so the allocations, their peak and the bytes still
live at exit must not depend on the number of calls. After the last call
`main` expects the patched cells and one constant cell in the destination; the
C program compares the same cells before it frees its buffers and exits.
"""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
C_PROGRAM = "experiments/compiler_validation/performance/StorageReuse.c"
ALLOCATION_COUNTER = "experiments/compiler_validation/performance/AllocationCounter.c"
SOURCES = ("experiments/compiler_validation/performance/storage_reuse.py", C_PROGRAM, ALLOCATION_COUNTER)
MODULE_KIND = "storage-program"
BLAS = False
# Scalar width in bytes and the number of 64-bit words of one cell.
KINDS = {"F64<RR>": (8, 1), "F64<CC>": (16, 2)}
ARGUMENTS = ("input", "work", "output")


def work(dims):
    """Cells copied by one call: the source into the scratch and the scratch into the destination."""
    rows, columns = dims
    return 2 * rows * columns


def layouts(kind, dims):
    """(offset in cells, leading dimension, capacity in cells) of the source, scratch and destination."""
    rows, columns = dims
    views = {"source": (1, rows + 1), "scratch": (0, rows), "destination": (2, rows + 3)}
    return {name: (offset, leading, offset + leading * columns) for name, (offset, leading) in views.items()}


def values(kind, dims):
    """The source fill, its patched cells, the scratch fill and the cells checked after the last call."""
    rows, columns = dims
    complex_ = KINDS[kind][1] == 2
    im = 1.0 if complex_ else 0.0
    fill, sentinel = (1.5, -0.25 * im), (-8.0, 4.0 * im)
    patches = [(0, 0, (0.75, 0.5 * im)), (rows - 1, columns - 1, (-2.5, 0.125 * im)),
               (rows // 2, columns // 3, (3.25, -1.75 * im))]
    checked = [*patches, (1, columns - 2, fill)]
    return fill, patches, sentinel, checked


def literal(kind, value):
    re, im = value
    return f"complex({re!r}, {im!r})" if KINDS[kind][1] == 2 else f"f64({re!r})"


def layout(kind, dims, name):
    rows, columns = dims
    offset, leading, _ = layouts(kind, dims)[name]
    return f"layout({offset * KINDS[kind][0]}, {rows}, {columns}, {leading}, false)"


def source(kind, dims, calls):
    rows, columns = dims
    fill, patches, sentinel, checked = values(kind, dims)
    capacities = {name: capacity for name, (_, _, capacity) in layouts(kind, dims).items()}
    stage = (f"resource fn stage(input: Read<{kind}, {rows}, {columns}>, work: ReadWrite<{kind}, {rows}, {columns}>,\n"
             f"    output: Write<{kind}, {rows}, {columns}> initializes) -> Unit {{\n"
             f"    copy(input, work);\n    copy(work, output);\n    value {{ () }}\n}}\n")
    lines = [f"allocate {name}: {kind}[{capacity}];" for name, capacity in capacities.items()]
    lines += [f"borrow init_source = write(source, {layout(kind, dims, 'source')});",
              f"fill(init_source, {literal(kind, fill)});"]
    lines += [f"store(init_source, {r}, {c}, {literal(kind, v)});" for r, c, v in patches]
    lines += ["release(init_source);", f"borrow init_scratch = write(scratch, {layout(kind, dims, 'scratch')});",
              f"fill(init_scratch, {literal(kind, sentinel)});", "release(init_scratch);",
              f"borrow input = read(source, {layout(kind, dims, 'source')});",
              f"borrow work = read_write(scratch, {layout(kind, dims, 'scratch')});",
              f"borrow output = write(destination, {layout(kind, dims, 'destination')});"]
    lines += [f"call stage({', '.join(ARGUMENTS)}) -> ();"] * calls
    lines += ["release(output); release(work); release(input);",
              f"borrow checked = read(destination, {layout(kind, dims, 'destination')});"]
    lines += [f"expect(checked, {r}, {c}, {literal(kind, v)});" for r, c, v in checked]
    lines += ["release(checked);", "drop(destination); drop(scratch); drop(source);"]
    body = "\n    ".join(lines)
    return f"{stage}\nresource fn main() -> Int {{\n    {body}\n    value {{ 0 }}\n}}\n"


def package(directory, kind, dims, calls):
    directory = Path(directory)
    directory.mkdir(parents=True)
    (directory / "Vastitas.toml").write_text('[package]\nname = "reuse_timing"\nversion = "0.1.0"\n'
                                             'edition = "2026"\nroot = "main.vast"\n')
    (directory / "main.vast").write_text(source(kind, dims, calls))
    return directory / "Vastitas.toml"


def c_header(kind, dims, calls):
    rows, columns = dims
    words = KINDS[kind][1]
    fill, patches, sentinel, checked = values(kind, dims)
    views = layouts(kind, dims)

    def cell(v):
        return "{{" + ", ".join(float(x).hex() for x in v[:words]) + "}}"

    def cells(entries):
        return "{" + ", ".join("{%d, %d, %s}" % (r, c, cell(v)) for r, c, v in entries) + "}"
    lines = [f"/* Generated by storage_reuse.py from the values of the Vastitas program. */",
             f"typedef struct {{ double part[{words}]; }} cell_t;",
             f"#define CASE_ROWS {rows}", f"#define CASE_COLUMNS {columns}", f"#define CASE_CALLS {calls}"]
    for name, (offset, leading, capacity) in views.items():
        upper = name.upper()
        lines += [f"#define {upper}_OFFSET {offset}", f"#define {upper}_LEADING {leading}",
                  f"#define {upper}_CAPACITY {capacity}"]
    lines += [f"static const cell_t fill_value = {cell(fill)}, sentinel = {cell(sentinel)};",
              f"static const struct {{ unsigned row, column; cell_t value; }} patches[{len(patches)}] = "
              f"{cells(patches)}, checked[{len(checked)}] = {cells(checked)};"]
    return "\n".join(lines) + "\n"


def call_sites(kind, dims, calls):
    """The runtime calls that the checked module must make: two copies per call, no pack and no GEMM."""
    return {"vq_storage_allocate": 3, "vq_storage_copy": 2 * calls, "vq_storage_drop": 3,
            "vq_storage_gemm": 0, "vq_storage_pack3": 0, "vq_storage_regroup3": 0}


def declared(kind, dims):
    """The storage effects that the checked program declares, before any run."""
    width = KINDS[kind][0]
    rows, columns = dims
    capacity = sum(capacity for _, _, capacity in layouts(kind, dims).values())
    return {"allocations": 3, "allocated_bytes": width * capacity,
            "copied_bytes_per_call": width * work(dims), "packed_bytes_per_call": 0,
            "source": "the checked module: three allocations before the first call, and per call two copies "
                      "through the loans that main passes to stage"}
