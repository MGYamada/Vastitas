#!/usr/bin/env python3
"""Check documented builds with the current CLI. Never run a Markdown shell block."""

import argparse
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
VERSION = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["package"]["version"]
COMMAND = "target/lake/release/vastitas build "
SHELL = re.compile(r"^```sh\n(.*?)^```[ \t]*$", re.M | re.S)
TEXT = re.compile(r"```text\n(.*?)\n```", re.S)


def inputs(command):
    """Allow only fixture paths and the flags used by these examples."""
    args = shlex.split(command[len(COMMAND):])
    if len(args) < 3 or args[-2] != "-o" or not re.fullmatch(r"(?:target/|/tmp/)[\w-]+", args[-1]):
        raise ValueError("expected an explicit executable path")
    output = args[-1]
    args = args[:-2]
    blas = "--openblas-prefix" in args
    if blas:
        if (len(args) < 3 or args[-2] != "--openblas-prefix"
                or args[-1] not in ("$PWD/target/openblas-0.3.34", "/path/to/openblas", "/path/to/openblas-0.3.34")):
            raise ValueError("expected --openblas-prefix PREFIX before -o")
        args = args[:-2]
    files = args[1:] if args[0] == "--manifest-path" else args
    if not files or len(files) % 2 == 0 or any(flag != "--lib" for flag in files[1::2]):
        raise ValueError("expected one input and optional --lib arguments")
    for name in files[::2]:
        if not re.fullmatch(r"(examples|tests/fixtures|stdlib)/[\w/-]+\.(vast|toml)", name):
            raise ValueError(f"unexpected source path {name}")
    return args, output, blas


def expectation(shell, output, after):
    """Read the adjacent diagnostic, shell transcript or prose result."""
    paragraph = " ".join(after.split("\n\n", 1)[0].split())
    run = output if output.startswith("/") else "./" + output
    if "`build` reports `E_UNSUPPORTED`" in paragraph:
        if f"In v{VERSION}, `build` reports `E_UNSUPPORTED`" not in paragraph or run in shell or "echo $?" in shell:
            raise ValueError("expected a versioned refusal without an invocation")
        return None
    if run not in shell.splitlines():
        raise ValueError(f"missing invocation {run}")
    stdout = []
    if after.startswith("```text\n"):
        transcript = TEXT.match(after)
        if not transcript:
            raise ValueError("unterminated transcript")
        lines = transcript[1].splitlines()
        lines = lines[lines.index("built " + output) + 1:]
        if "echo $?" in shell:
            return int(lines.pop()), stdout, lines
        paragraph = " ".join(after[transcript.end():].strip().split("\n\n", 1)[0].split())
    elif "writes these lines" in paragraph:
        transcript = TEXT.match(after.partition("\n\n")[2].lstrip())
        if not transcript:
            raise ValueError("missing output lines")
        lines = transcript[1].splitlines()
    elif "writes no line" in paragraph or "executable returns" in paragraph:
        lines = []
    else:
        description = paragraph.split("exits with status")[0]
        # The guide names both streams explicitly for println! examples.
        # Older show!-only prose and transcripts describe standard error.
        tagged = re.findall(r"`([^`]+)` to standard (output|error)\b", description)
        if tagged:
            stdout = [line for line, stream in tagged if stream == "output"]
            lines = [line for line, stream in tagged if stream == "error"]
        else:
            lines = re.findall(r"`([^`]+ = [^`]+)`", description)
        if not stdout and not lines:
            raise ValueError("missing documented output")
    status = re.search(r"(?:exits with status|executable returns) (\d+)\b", paragraph)
    if not status:
        raise ValueError("missing documented exit status")
    return int(status[1]), stdout, lines


def examples(page):
    source = page.read_text(encoding="utf-8")
    found = 0
    for fence in SHELL.finditer(source):
        shell = fence[1].replace("\\\n", " ")
        for line in shell.splitlines():
            if line.startswith(COMMAND):
                found += 1
                args, output, blas = inputs(line)
                yield args, blas, expectation(shell, output, source[fence.end():].lstrip())
    if found != source.count(COMMAND):
        raise ValueError("build command outside a supported sh block")


def invoke(args):
    return subprocess.run(args, cwd=ROOT, capture_output=True, timeout=90)


def verify(cli, args, prefix, expected):
    checked = invoke([cli, "check", *args])
    if checked.returncode or checked.stderr:
        raise ValueError(f"unexpected check result {checked}")
    with tempfile.TemporaryDirectory(prefix="vastitas-book-") as directory:
        exe = Path(directory) / "program"
        flags = ["--openblas-prefix", prefix] if prefix else []
        if prefix and sys.platform.startswith("linux"):
            flags += ["--native-cc", "cc"]
        if expected is None:
            exe.write_bytes(b"preserve existing output")
            previous = exe.stat()
        built = invoke([cli, "build", *args, *flags, "-o", exe])
        if expected is None:
            code = re.search(rb"\bE_[A-Z_0-9]+\b", built.stderr)
            if (built.returncode != 1 or not code or code[0] != b"E_UNSUPPORTED"
                    or built.stdout or exe.is_symlink() or not exe.is_file()
                    or exe.stat().st_ino != previous.st_ino or exe.read_bytes() != b"preserve existing output"):
                raise ValueError(f"expected E_UNSUPPORTED, got {built}")
            return
        if built.returncode or built.stderr:
            raise ValueError(f"unexpected build result {built}")
        result = invoke([exe])
        status, printed, shown = expected
        stdout = "".join(line + "\n" for line in printed).encode()
        stderr = "".join(line + "\n" for line in shown).encode()
        if (result.returncode, result.stdout, result.stderr) != (status, stdout, stderr):
            raise ValueError(f"expected exit {status}, stdout {stdout!r}, stderr {stderr!r}, got {result}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=ROOT / "target/lake/release/vastitas")
    parser.add_argument("--openblas-prefix", type=Path)
    parser.add_argument("--only-openblas", action="store_true")
    opts = parser.parse_args()
    if opts.only_openblas and not opts.openblas_prefix:
        parser.error("--only-openblas requires --openblas-prefix")
    version = invoke([opts.cli.resolve(), "--version"])
    if version.returncode or version.stdout.split()[:2] != [b"vastitas", VERSION.encode()]:
        parser.error(f"expected vastitas {VERSION}, got {version.stdout!r}")
    count = refused = skipped = 0
    for page in [ROOT / "README.md", *sorted((ROOT / "docs").rglob("*.md"))]:
        try:
            for args, blas, expected in examples(page):
                if (blas and not opts.openblas_prefix) or (not blas and opts.only_openblas):
                    skipped += 1
                    continue
                print(page.relative_to(ROOT), *args, flush=True)
                verify(opts.cli.resolve(), args, opts.openblas_prefix.resolve() if blas else None, expected)
                count += 1
                refused += expected is None
        except (ValueError, OSError, subprocess.TimeoutExpired) as error:
            raise SystemExit(f"{page.relative_to(ROOT)}: {error}") from error
    if not count:
        raise SystemExit("no matching builds")
    print(f"{count} examples checked, {refused} documented refusals, {skipped} skipped")


if __name__ == "__main__":
    main()
