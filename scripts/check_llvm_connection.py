#!/usr/bin/env python3
"""Check that the generated Rust connection to LLVM holds no code.

`cli/LLVM/Generate.lean` writes the file from the declarations in
`cli/LLVM/API.lean`. One grammar covers the whole file: the two imports, the
values of the enumerations, and one constant for each LLVM function, which
holds the function of the same name."""
import argparse
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
HEADER = """// Generated from cli/LLVM/API.lean.
use llvm_sys::{
    analysis::*, core::*, error::*, ir_reader::*, prelude::*, target::*, target_machine::*,
    transforms::pass_builder::*,
};
use std::ffi::{c_char, c_uint};

"""
VALUE = re.compile(r"const _: \(\) = assert!\(LLVM\w+::LLVM\w+ as u32 == \d+\);\n")
TYPE = r"(?:\*(?:mut|const) )*(?:LLVM\w+|c_char|c_uint|usize)"
# A wrapped function type has a trailing comma on every parameter.
# Permit line breaks only at the three places emitted by rustConstant.
BREAK = r"(?: |\n    )"
ARGUMENTS = r"(?:" + TYPE + r"(?:, " + TYPE + r")*|\n(?:    " + TYPE + r",\n)+)?"
FUNCTION = re.compile(
    r'#\[unsafe\(no_mangle\)\]\n'
    r'static vllvm_sys_(LLVM\w+):' + BREAK + r'unsafe extern "C" fn\(' + ARGUMENTS + r'\)'
    r'(?: -> ' + TYPE + r')? =' + BREAK + r'(LLVM\w+);\n')


def functions(source):
    """The LLVM functions that `source` names, or an error for any other text."""
    if not source.startswith(HEADER):
        raise ValueError("unexpected header")
    position = len(HEADER)
    while match := VALUE.match(source, position):
        position = match.end()
    names = []
    while position < len(source):
        match = FUNCTION.match(source, position)
        if not match:
            line = source.count("\n", 0, position) + 1
            raise ValueError(f"line {line}: expected a constant that holds an LLVM function")
        if match[1] != match[2]:
            raise ValueError(f"{match[1]} holds {match[2]}")
        names.append(match[1])
        position = match.end()
    if not names or len(set(names)) != len(names):
        raise ValueError("expected each LLVM function once")
    return names


def check_package(directory):
    """The package next to which Lake writes `lib.rs` has one pinned dependency and no Rust."""
    files = {path.relative_to(directory).as_posix() for path in directory.rglob("*") if path.is_file()}
    if files != {"Cargo.toml", "Cargo.lock"}:
        raise ValueError(f"unexpected files of the connection: {sorted(files)}")
    manifest = tomllib.loads((directory / "Cargo.toml").read_text())
    if set(manifest) != {"package", "lib", "dependencies", "profile", "workspace"} or "build" in manifest["package"]:
        raise ValueError("unexpected sections in the manifest of the connection")
    if manifest["lib"] != {"name": "vastitas_llvm_connection", "path": "lib.rs", "crate-type": ["staticlib"]}:
        raise ValueError("the connection must be the static library of the generated lib.rs")
    if manifest["dependencies"] != {"llvm-sys": {"version": "=231.0.1", "default-features": False,
                                                 "features": ["disable-alltargets-init", "no-llvm-linking"]}}:
        raise ValueError("the connection must depend on the pinned llvm-sys only")
    packages = tomllib.loads((directory / "Cargo.lock").read_text())["package"]
    locked = {package["name"]: package for package in packages}
    if len(locked) != len(packages):
        raise ValueError("the lock file has two versions of one package")
    if locked.get("llvm-sys", {}).get("version") != "231.0.1":
        raise ValueError("the lock file has another llvm-sys")
    needed, waiting = set(), [manifest["package"]["name"]]
    while waiting:
        name = waiting.pop()
        if name not in needed:
            needed.add(name)
            waiting += locked[name].get("dependencies", []) if name in locked else []
    if needed != set(locked):
        raise ValueError(f"the lock file does not hold exactly the dependencies: {sorted(needed ^ set(locked))}")
    for name in needed - {manifest["package"]["name"]}:
        if locked[name].get("source") != REGISTRY or not re.fullmatch(r"[0-9a-f]{64}", locked[name].get("checksum", "")):
            raise ValueError(f"the lock file does not pin {name} to a published package")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="the generated lib.rs")
    args = parser.parse_args()
    check_package(ROOT / "llvm/connection")
    names = functions(args.source.read_text())
    print(f"The connection names {len(names)} LLVM functions and holds no code.")


if __name__ == "__main__":
    main()
