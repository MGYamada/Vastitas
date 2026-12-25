#!/usr/bin/env python3
"""Dump the Lean module texts that verify.py generates for one program.

Development only. This runs the generation half of verify.py: the public
--llvm-proof-input publication, read_sources, Capture.lean, the declaration and
authority modules, the flow helpers and the certificate. With
--require-source-program Capture.lean also traces each package manifest, and
the public source-program modules are generated. Nothing is elaborated
or checked. The JSON fixture records the inputs those generators consumed and
the module texts they returned, for the Rust verifier's differential tests.
"""
import argparse
from itertools import chain
import json
import os
from pathlib import Path
import subprocess
import tempfile

import verify
from verify import fast, require
from source_decode import declaration_modules
import source_program


def physical_name(name):
    try:
        return name.decode("utf-8")
    except UnicodeDecodeError:
        return list(name)


def declarations(args, cmd, source):
    """Decode the wire of any checked program, also outside the boxed LLVM fragment."""
    printed = subprocess.run([*cmd, "--print-function-revision"], cwd=source.parent, capture_output=True,
                             timeout=args.timeout, check=True)
    revision_text = printed.stdout.decode("utf-8")
    wire = json.loads(revision_text, object_pairs_hook=fast.unique_fields)["input"]
    require(wire["version"] == 10, "expected wire 10")
    return {
        "generator": "experiments/compiler_validation/boxed_certificate/dump_modules.py",
        "declarations_only": True,
        "revision": revision_text,
        "modules": [[name, text] for name, text in declaration_modules(wire)],
    }


def dump(args, work):
    source = args.manifest_path.resolve(strict=True) if args.manifest_path else args.source.absolute()
    frontend = str(args.frontend.resolve(strict=True))
    cmd = [frontend, "check", *(["--manifest-path"] if args.manifest_path else []), source.name]
    libraries = [os.path.relpath(lib.absolute(), source.parent) for lib in args.lib]
    for library in libraries:
        cmd.extend(["--lib", library])
    if args.declarations_only:
        return declarations(args, cmd, source)
    prefix = fast.pinned_lean()
    lean = verify.lean_command(prefix, args.memory)
    env = verify.environment(work, prefix)
    preview = subprocess.run([*cmd, "--llvm-proof-input", "--target-triple", args.target_triple,
                              "--data-layout", args.data_layout], cwd=source.parent, capture_output=True,
                             timeout=args.timeout, check=True)
    publication_text = preview.stdout.decode("utf-8")
    proof_input = work / "proof-input.json"
    proof_input.write_bytes(preview.stdout)
    publication = json.loads(publication_text, object_pairs_hook=fast.unique_fields)
    revision, llvm = publication["revision"], publication["llvm"]
    require(revision["input"]["version"] == 10, "expected wire 10")
    flat_names = None if args.manifest_path else [source.name, *libraries]
    sources = verify.read_sources(revision["input"], source, flat_names)
    # The selection below repeats verify(): source texts, graph kind and certificate goal.
    package_paths = [os.fsencode(owner) for owner, _, _, _ in sources.graph.packages] if args.manifest_path else []
    manifest_paths = set(package_paths)
    source_texts = {}
    request = args.require_source_program and source_program.has_request(revision["input"])
    if args.require_source_program:
        for path, _, text in sources.files:
            if path in manifest_paths:
                continue
            source_texts.setdefault(text, len(source_texts))
        source_program.check_source_texts((text for path, _, text in sources.files if path not in manifest_paths),
                                          bool(args.manifest_path), request)
    graph = {"boxed-control-flow": "flow", "boxed-exact-program": "program", "finite-program": "finite",
             "storage-program": "storage", "storage-gemm-program": "storage", "entry-status": "entry",
             "assembled-bool": "dispatch", "boxed-exact-library": "library", "static-call": "forward",
             "unary-lookup": "lookup", "binary-lookup": "binary"}[llvm["kind"]]
    data = llvm["ir"].encode("utf-8")
    traces, scan_traces, trace_arguments, _ = verify.source_traces(
        work, sources.files, manifest_paths if args.require_source_program else set(), args.require_source_program,
        request)
    request_trace = work / "requests.jsonl" if request else None
    capture = subprocess.run([*lean, "--run", verify.CAPTURE, "capture", proof_input, args.target_triple,
                              args.data_layout, graph, *(["requests", "requests.jsonl"] if request else []),
                              *trace_arguments[0]], cwd=work, env=env,
                             capture_output=True, timeout=args.timeout)
    require(capture.returncode == 0, "capture failed: " + capture.stderr.decode(errors="replace")[:1200])
    for arguments in trace_arguments[1:]:
        result = subprocess.run([*lean, "--run", verify.CAPTURE, "trace", *arguments], cwd=work, env=env,
                                capture_output=True, timeout=args.timeout)
        require(result.returncode == 0, "source trace failed: " + result.stderr.decode(errors="replace")[:1200])
    model_text = capture.stdout.decode("utf-8")
    model = json.loads(model_text, object_pairs_hook=fast.unique_fields)
    require(model["kind"] == graph and model["ir"].encode("utf-8") == data, "captured model and public LLVM bytes differ")
    modules = list(chain(declaration_modules(revision["input"]),
                         verify.authority_modules(revision, model, args.target_triple, args.data_layout, data,
                                                  sources, source_texts)))
    helpers = [list(helper) for helper in verify.helper_modules(model)]
    module, proof, goal = "Authority", verify.PROOF, verify.GOAL
    if graph == "flow":
        module, proof = "FlowEvaluation", verify.FLOW_PROOF
    elif graph == "finite":
        module, proof = "FinitePrinting", verify.FINITE_PROOF
    elif graph == "storage":
        module, proof = "StorageGraph", verify.STORAGE_PROOF
    elif graph == "entry":
        module, proof = "EntryPrinting", verify.ENTRY_PROOF
    elif graph == "dispatch":
        module, proof = "DispatchPrinting", verify.ENTRY_PROOF
    elif graph == "library":
        module, proof = "LibraryPrinting", verify.LIBRARY_PROOF
    elif graph in verify.TABLE_PRINTERS:
        module, proof = verify.TABLE_PRINTERS[graph][0], verify.TABLE_PROOF
    source_proof = {}
    if args.require_source_program:
        # The source-program phase of verify(): one cursor trace per manifest
        # and one segment trace per scanned text, in file order, or with a
        # request the trace of its package walk.
        def recorded(traced):
            return [[physical_name(path), trace.read_bytes().decode("utf-8")] for path, trace in traced.items()]
        source_proof = {
            "manifest_traces": recorded(traces),
            "scan_traces": recorded(scan_traces),
            "program_modules": [[name, text] for name, text in source_program.program_modules(
                sources.files, module, traces, scan_traces, request_trace, package_paths, source_texts)],
        }
        if request_trace is not None:
            source_proof["request_trace"] = request_trace.read_bytes().decode("utf-8")
        module, goal, proof = "SourceProgram", "VastitasProof.sourceObligation", "⟨publicSource, " + proof + "⟩"
    goal = goal.rsplit(".", 1)[1]
    # Physical files to recreate, relative to the directory of the named source.
    directory = source.parent
    files = {}
    for path, (_, _, text) in zip(sources.locations, sources.files, strict=True):
        relative = os.path.relpath(path, directory)
        require(not relative.startswith(".."), "physical input outside the source directory")
        files.setdefault(relative, text)
    graph_rows = sources.graph
    return {
        "generator": "experiments/compiler_validation/boxed_certificate/dump_modules.py",
        "manifest": args.manifest_path is not None,
        "source": source.name,
        "flat_names": flat_names,
        "target_triple": args.target_triple,
        "data_layout": args.data_layout,
        "require_source_program": args.require_source_program,
        "publication": publication_text,
        "model": model_text,
        "files": [{"path": path, "text": text} for path, text in files.items()],
        "physical_inputs": {
            "files": [{"name": physical_name(name), "offset": offset, "text": text}
                      for name, offset, text in sources.files],
            "entry": sources.entry,
            "graph": {"file": graph_rows.file, "root": graph_rows.root, "legacy_geometry": graph_rows.legacy_geometry,
                      "packages": [[path, name, version, [list(edge) for edge in edges]]
                                   for path, name, version, edges in graph_rows.packages]},
        },
        "source_texts": list(source_texts),
        "modules": [[name, text] for name, text in modules],
        "helper_modules": helpers,
        "certificate": {"proof": proof, "module": module, "goal": goal,
                        "text": verify.certificate(proof, module, goal)},
        **source_proof,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sources = p.add_mutually_exclusive_group(required=True)
    sources.add_argument("--manifest-path", type=Path)
    sources.add_argument("--source", type=Path)
    p.add_argument("--lib", action="append", type=Path, default=[], help="flat source library, in load order")
    p.add_argument("--frontend", type=Path, default=verify.ROOT / "target/debug/vastitas")
    p.add_argument("--target-triple")
    p.add_argument("--data-layout")
    p.add_argument("--require-source-program", action="store_true")
    p.add_argument("--declarations-only", action="store_true",
                   help="record only the declaration modules of --print-function-revision")
    p.add_argument("--timeout", type=int, default=120, help="wall seconds per subprocess")
    p.add_argument("--output", type=Path, required=True)
    verify.add_memory_argument(p)
    args = p.parse_args()
    if args.manifest_path and args.lib:
        p.error("--lib requires a flat source")
    if not args.declarations_only and not (args.target_triple and args.data_layout):
        p.error("--target-triple and --data-layout are required")
    with tempfile.TemporaryDirectory(prefix="vastitas-dump-modules-") as tmp:
        fixture = dump(args, Path(tmp))
    args.output.write_text(json.dumps(fixture, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
