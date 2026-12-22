#!/usr/bin/env python3
"""Compare the frontend's table of indexed primitives with the kernel's.

The kernel's `families` (lean-kernel/VastitasKernel/IndexedPrimitiveFamilies.lean)
list every indexed primitive's wire form: the `op` and the exact fields in wire
order with their kinds. The frontend's `primitives` (cli/Frontend/Indexed.lean)
add how the source spells each field. The two packages do not import each
other, so this script prints both tables with Lean, by `scripts/primitive_table.lean`
and `scripts/frontend_primitives.lean`, and fails on any difference. It builds
both modules first, so no table comes from a stale `.olean`.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
KERNEL = ("lean-kernel", "VastitasKernel.IndexedPrimitiveFamilies", "scripts/primitive_table.lean")
FRONTEND = (".", "cli.Frontend.Indexed", "scripts/frontend_primitives.lean")


def printed(root: Path, package: str, module: str, script: str) -> object:
    lake = ["lake", "-d", package]
    for command in ([*lake, "build", module], [*lake, "env", "lean", script]):
        run = subprocess.run(command, cwd=root, capture_output=True, text=True)
        if run.returncode != 0:
            raise RuntimeError(f"{' '.join(command)} failed:\n{run.stdout}{run.stderr}")
    try:
        return json.loads(run.stdout)
    except json.JSONDecodeError as error:
        raise RuntimeError(f"{script} printed something other than one JSON value ({error}):\n{run.stdout}")


def spelled(primitive: dict) -> str:
    fields = ", ".join(f"{field['name']}: {field['kind']}" for field in primitive["fields"])
    return f"{primitive['op']}({fields})"


def compare(kernel: list[dict], frontend: list[dict]) -> list[str]:
    """Every difference of the two tables, in the order of the kernel's."""
    errors = []
    for name, table in (("kernel", kernel), ("frontend", frontend)):
        ops = [primitive["op"] for primitive in table]
        if not ops:
            errors.append(f"the {name}'s table is empty")
        errors += [f"the {name} has `{op}` more than once" for op in dict.fromkeys(ops) if ops.count(op) > 1]
    if errors:
        return errors
    ours = {primitive["op"]: spelled(primitive) for primitive in frontend}
    for primitive in kernel:
        theirs, found = spelled(primitive), ours.pop(primitive["op"], None)
        if found is None:
            errors.append(f"the frontend does not read {theirs}")
        elif found != theirs:
            errors.append(f"the kernel admits {theirs}, and the frontend writes {found}")
    return errors + [f"the kernel does not admit {primitive}" for primitive in ours.values()]


def main(root: Path = ROOT) -> int:
    try:
        kernel, frontend = printed(root, *KERNEL), printed(root, *FRONTEND)
    except (OSError, RuntimeError) as error:
        print(error, file=sys.stderr)
        return 1
    errors = compare(kernel, frontend)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"cli/Frontend/Indexed.lean: matches the kernel's {len(kernel)} primitive families")
    return 0


if __name__ == "__main__":
    sys.exit(main())
