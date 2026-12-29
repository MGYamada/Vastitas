#!/usr/bin/env python3
"""Exercise the live proof using the complete boxed program from the LLVM corpus."""
from argparse import ArgumentParser, Namespace
from base64 import b64encode
from copy import deepcopy
import filecmp
import json
import os
import random
import shutil
import subprocess
from pathlib import Path
import sys
import tempfile
import time

import verify
import source_decode
from verify import fast, require

sys.path.insert(0, str(verify.ROOT / "scripts"))
from proof_worker import run_proof_worker


BOOL_COMPARISON = ("bool-comparison", "BoolComparison", "apply equality;", 4, 2**128 + 10, 2**128 + 7)
DEPENDENCY_MANIFEST = '[package]\nedition="2026"\nname="dep"\nversion="0.1.0"\nroot="main.vast"\n'
DEPENDENCY_UNIT = "pub fn helper(x: Int) -> Int { x + x }\n"
PACKAGE_NESTING = json.loads((verify.ROOT / "lean-kernel/compiler-limits.json").read_bytes())["packageNesting"]


def published_revision(directory):
    with (directory / "proof-input.json").open(encoding="utf-8") as stream:
        return json.load(stream, object_pairs_hook=fast.unique_fields)["revision"]


def check_method_selection(work, source, check, label, fixture, apply, functions, selected_result, default_result):
    body = (verify.ROOT / f"llvm/fixtures/{fixture}.vast").read_text()
    require(body.count(apply) == 1, f"{label}: expected one selection")
    source.write_text(body)
    selected, _ = check(label, "official")
    candidate = work / label / "sealed.ndjson"
    peer, _ = check(f"{label}-fast", "fast", candidate=candidate)
    retained = verify.ROOT / f"llvm/src/{label}.ll"
    require(selected["integer_result"] == str(selected_result) and selected["functions"] == functions
            and selected["certificate"] == peer["certificate"]
            and (work / label / "preview.ll").read_bytes() == retained.read_bytes(),
            f"{label}: incorrect selected method, result or module")
    source.write_text(body.replace(apply, ""))
    default, _ = check(f"{label}-default", "official")
    require(default["integer_result"] == str(default_result)
            and default["revision_sha256"] != selected["revision_sha256"], f"{label}: wrong default method")
    if label == "bool-comparison":
        saved = work / f"{label}-default" / "sealed.ndjson"
        replay, _ = check(f"{label}-default-fast", "fast", candidate=saved)
        require(replay["certificate"] == default["certificate"], "wrong default comparison certificate")
    check(f"{label}-stale", "fast", candidate=candidate, rejection="declaration environment differs")
    candidate.unlink()
    (work / f"{label}-default" / "sealed.ndjson").unlink()


def check_public_mode(work, frontend, args, reference, mode):
    """Run the public driver's verifier (#282) and compare it with the reference.

    The driver always adds the public source-program proof, so the reference
    must be a --require-source-program run of the same input. A package
    reference traces its manifests, and the same certificate means that the
    driver's proof checks the same manifest traces."""
    verifier = "Lean 4.35.0 leanchecker" if mode == "official" else "nanoda 0.4.19"
    target = ["--target-triple", args.target_triple, "--data-layout", args.data_layout, f"--mode={mode}"]
    if args.manifest_path:
        command = [frontend, "check", "--manifest-path", args.manifest_path.name, *target]
    else:
        command = [frontend, "check", args.source.name, *target]
    receipt = json.loads(subprocess.check_output(command, cwd=work, timeout=1800))
    traced = reference["manifest_traces"]
    require(receipt["status"] == "passed" and receipt["mode"] == mode and receipt["verifier"] == verifier
            and receipt["official_kernel_checked"] is (mode == "official")
            and receipt["public_source_program_checked"] is True and reference["public_source_program_checked"]
            and (traced > 0 if args.manifest_path else traced == 0)
            and all(receipt[key] == reference[key] for key in (
                "bytes", "llvm_sha256", "revision_sha256", "certificate", "exported_declarations",
                "functions", "integer_result", "physical_inputs", "fast_coverage")),
            f"public --mode={mode} differs from the reference verifier")
    print(f"public --mode={mode} passed ({receipt['exported_declarations']} exported declarations)", flush=True)


def public_reference(work, args, check, label):
    """The reference run that the public driver must match: with the public
    source-program proof and the driver's batches of generated modules."""
    args.require_source_program, args.modules_per_worker = True, verify.MODULES_PER_WORKER
    try:
        reference, _ = check(label, "fast")
    finally:
        args.require_source_program, args.modules_per_worker = False, 1
    (work / label / "sealed.ndjson").unlink()
    return reference


def check_snapshot(work):
    """Exercise a prefix boundary inside a chunk and an existing destination."""
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        authority, candidate, sealed = (Path(tmp) / n for n in ("authority", "candidate", "sealed"))
        prefix = b"a" * (fast.CHUNK + 1)
        suffix = b"proof" * (fast.CHUNK // 5 + 1)
        authority.write_bytes(prefix)
        for contents, diagnostic in [
            (prefix[:-1] + b"b" + suffix, "declaration environment differs"),
            (prefix[:-1] + b"b", "declaration environment differs"),
            (prefix[:-1], "declaration environment differs"),
            (prefix, "proof suffix"),
        ]:
            candidate.write_bytes(contents)
            try:
                verify.snapshot(candidate, authority, sealed)
            except ValueError as error:
                require(diagnostic in str(error), str(error))
            else:
                raise ValueError("accepted a changed or incomplete certificate")
            require(authority.read_bytes() == prefix and not sealed.exists(), "changed authority after rejection")
        candidate.write_bytes(prefix + suffix)
        sealed.write_bytes(b"previous")
        try:
            verify.snapshot(candidate, authority, sealed)
        except FileExistsError:
            pass
        else:
            raise ValueError("overwrote an existing snapshot")
        require(authority.read_bytes() == prefix and sealed.read_bytes() == b"previous", "failed snapshot changed files")
        sealed.unlink()
        verify.snapshot(candidate, authority, sealed)
        require(sealed.samefile(authority), "sealed export duplicates the private authority on disk")
        require(verify.private_file_bytes(Path(tmp)) == 2 * (len(prefix) + len(suffix)),
                "private disk accounting counted the sealed hard link twice")
        authority.unlink()
        candidate.write_bytes(b"later")
        require(sealed.read_bytes() == prefix + suffix, "sealed proof depends on the candidate")


def run(work, suite, frontend, memory, *, file_counts=(), declaration_counts=(), library_bytes=(), entry_bytes=(), manifest_bytes=(),
        aggregate_bytes=(), dependency_bytes=(), package_depths=(), package_widths=(), packaged=False, with_entry_comment=False,
        distinct_aggregate_comments=False, require_source_program=False, timeout=120):
    # Both modes consume the same public path, bytes, target and function revision.
    source = work / "main.vast"
    source.write_bytes((verify.ROOT / "llvm/fixtures/BoxedProgram.vast").read_bytes())
    if with_entry_comment:
        with source.open("ab") as stream:
            stream.write(b"//" + b"0123456789abcdef" * 4096 + b"\n")
    target = json.loads(verify.official.TARGET_REPORT.read_bytes())["target"]
    args = Namespace(source=source, lib=[], manifest_path=None, frontend=frontend,
                     mode="official", candidate=None, save_candidate=None, timeout=timeout, memory=memory,
                     distinct_aggregate_comments=distinct_aggregate_comments,
                     require_source_program=require_source_program,
                     target_triple=target["triple"], data_layout=target["layout"])

    def check(label, mode, *, candidate=None, rejection=None, keep_authority=False, keep_snapshot=False):
        private = work / label
        private.mkdir()
        args.mode, args.candidate = mode, candidate
        report = {"phases": []}
        started = time.monotonic()
        try:
            roots = verify.verify(args, private, report)
            report["wall_seconds"] = time.monotonic() - started
        except ValueError as e:
            if rejection is None or rejection not in str(e):
                print(f"{label} ({mode}) failed: {e}", flush=True)
                raise
            print(f"{label} rejected ({rejection})", flush=True)
            return report, None
        finally:
            # The generated export is already sealed. Keep the authority modules
            # only for the producer that elaborates the alternate proof terms.
            for result in report["phases"]:
                if result["phase"] in {"evaluation", "printing"} or result["status"] != "passed":
                    print(f"{label} {result['phase']}: {result['status']}, {result['wall_seconds']:.2f}s, "
                          f"{result['peak_rss_bytes'] / 1024**2:.1f} MiB peak RSS", flush=True)
            for name in ("authority.ndjson", "generated.ndjson", "Certificate.olean"):
                (private / name).unlink(missing_ok=True)
            if not keep_authority:
                for name in ("Authority.olean", "FlowEvaluation.olean"):
                    (private / name).unlink(missing_ok=True)
                for path in private.glob("Source*.olean"):
                    path.unlink()
            if candidate is not None and not keep_snapshot:
                (private / "sealed.ndjson").unlink(missing_ok=True)
        require(rejection is None, f"{label} accepted an invalid candidate")
        require(report["public_source_program_checked"] == args.require_source_program,
                f"{label}: incorrect public source proof endpoint")
        print(f"{label} passed ({report['bytes']} LLVM bytes, "
              f"{report['exported_declarations']} exported declarations)", flush=True)
        return report, roots

    if declaration_counts:
        args.manifest_path, _, unit = dependency_files(
            work, "pub fn main() -> Int { dep::units::helper(21) }\n", DEPENDENCY_UNIT, DEPENDENCY_MANIFEST)
        args.source = None
        reference = subprocess.check_output(
            [frontend, "check", "--manifest-path", args.manifest_path.name, "--llvm-preview",
             "--target-triple", args.target_triple, "--data-layout", args.data_layout], cwd=work, timeout=timeout)
        for count in declaration_counts:
            with unit.open("w") as stream:
                stream.write(DEPENDENCY_UNIT)
                size = len(DEPENDENCY_UNIT)
                for i in range(count):
                    line = f"pub indexed marker Marker{i};\n"
                    size += len(line)
                    require(size <= 16 * 1024**2, "generated dependency exceeds the physical input limit")
                    stream.write(line)
            value = check_file_sample(work, check, "indexed-markers", count, 5, reference)
            require(value == "42", "adding unused markers must preserve the dependency call result")
        return
    if dependency_bytes:
        check_dependency_scale(work, args, check, dependency_bytes)
        return
    if manifest_bytes:
        check_manifest_scale(work, args, check, manifest_bytes)
        return
    if package_widths:
        check_package_widths(work, args, check, package_widths)
        return
    if package_depths:
        check_package_depths(work, args, check, package_depths)
        return
    if file_counts or library_bytes or entry_bytes or aggregate_bytes:
        if require_source_program and not packaged:
            check_public_source_controls(work, args, check)
        check_file_scale(work, args, check, file_counts, library_bytes, entry_bytes, aggregate_bytes, packaged)
        return
    if suite == "inputs":
        check_physical_inputs(work, args, source, check)
        return
    if suite == "finite":
        check_finite_program(work, args, check)
        return
    if suite == "storage":
        check_storage_program(work, args, check)
        return
    if suite == "entry":
        check_entry_programs(work, args, check)
        return
    if suite == "library":
        check_library_programs(work, args, check)
        return
    if suite in {"assembly", "host"}:
        args.source = None
        args.manifest_path = work / "Vastitas.toml"
        args.manifest_path.write_text('[package]\nname = "boxed_pairs"\nversion = "0.1.0"\n'
                                      'edition = "2026"\nroot = "main.vast"\n')
        if suite == "host":
            check_method_selection(work, source, check, *BOOL_COMPARISON)
            # The public driver traces the package manifest for its source proof.
            reference = public_reference(work, args, check, "public-package-reference")
            check_public_mode(work, frontend, args, reference, "fast")
            return
        source.write_bytes((verify.ROOT / "llvm/fixtures/BoxedPairs.vast").read_bytes())
        checked, _ = check("pairs", "official")
        pair_dir = work / "pairs"
        replay, _ = check("pairs-fast", "fast", candidate=pair_dir / "sealed.ndjson")
        require(checked["certificate"] == replay["certificate"] and checked["physical_inputs"] == 2
                and checked["functions"] == 5
                and checked["integer_result"] == "42", "wrong assembled pair method or entry value")
        require((pair_dir / "preview.ll").read_bytes() == (verify.ROOT / "llvm/src/boxed-pairs.ll").read_bytes(),
                "pair certificate differs from the retained LLVM module")
        (pair_dir / "sealed.ndjson").unlink()
        magnitude = 2**128 + 43
        for case in [
            BOOL_COMPARISON,
            ("selected-projection", "SelectedProjection", "apply second_field;", 5, 19, 7),
            ("assembled-comparison", "ComparisonMethod", "apply ordered;", 3, 42, 7),
            ("assembled-negation", "AssembledNegation", "apply reversing;", 4, -magnitude, magnitude),
        ]:
            check_method_selection(work, source, check, *case)
        conversion_source = (verify.ROOT / "llvm/fixtures/AssembledConversion.vast").read_text()
        source.write_text(conversion_source)
        converted, _ = check("conversion", "official")
        conversion = work / "conversion"
        conversion_replay, _ = check("conversion-fast", "fast", candidate=conversion / "sealed.ndjson")
        require(converted["integer_result"] == str(2**128 + 43) and converted["functions"] == 3
                and converted["certificate"] == conversion_replay["certificate"], "wrong assembled Nat conversion")
        require((conversion / "preview.ll").read_bytes() ==
                (verify.ROOT / "llvm/src/assembled-conversion.ll").read_bytes(), "different conversion module")
        body = "{ int(x) }"
        require(conversion_source.count(body) == 1, "expected one selected conversion body")
        source.write_text(conversion_source.replace(body, "{ let y: Nat = x; int(y) }"))
        bound, _ = check("conversion-bound-local", "official")
        bound_dir = work / "conversion-bound-local"
        require((bound_dir / "preview.ll").read_bytes() == (conversion / "preview.ll").read_bytes()
                and bound["integer_result"] == converted["integer_result"]
                and bound["revision_sha256"] != converted["revision_sha256"],
                "the method-local binding must preserve the LLVM bytes and change the function revision")
        source.write_text(conversion_source)
        stale, _ = check("conversion-stale-body", "fast", candidate=bound_dir / "sealed.ndjson",
                         rejection="declaration environment differs")
        require(stale["revision_sha256"] == converted["revision_sha256"],
                "stale replay must check the restored unbound method")
        (conversion / "sealed.ndjson").unlink()
        (bound_dir / "sealed.ndjson").unlink()
        check_borrowed_operator(work, args, check)
        return

    check_snapshot(work)
    generated, roots = check("fast", "fast", keep_authority=True)
    official, _ = check("official", "official", candidate=work / "fast/sealed.ndjson", keep_snapshot=True)
    for key in ("bytes", "llvm_sha256", "revision_sha256", "integer_result"):
        require(official[key] == generated[key], "modes disagree on " + key)
    require(official["functions"] == 4 and int(official["integer_result"]) == (-2 * (2**128 + 1)) // 3,
            "incorrect direct-call module or unprojected Euclidean quotient")
    retained = (verify.ROOT / "llvm/src/boxed-program.ll").read_bytes()
    for mode in ("official", "fast"):
        require((work / mode / "preview.ll").read_bytes() == retained, "different bytes from the Lean-checked corpus")
    require(official["official_replay"] and "checked_declarations" in generated, "missing named verifier")
    require(filecmp.cmp(work / "official/sealed.ndjson", work / "fast/sealed.ndjson", shallow=False),
            "both workers must receive the identical complete export")
    # The public driver ports this verifier (#282), always with the public
    # source-program proof. Each mode's receipt names its checker and seals the
    # same certificate for the same revision as the reference.
    reference = public_reference(work, args, check, "public-reference")
    for mode in ("official", "fast"):
        check_public_mode(work, frontend, args, reference, mode)

    (work / "official/sealed.ndjson").unlink()
    (work / "fast/sealed.ndjson").unlink()

    # Elaborate independently valid proof terms in the producer directory. Only
    # the NDJSON leaves it. Each verifier regenerates Authority in a fresh directory.
    producer = work / "fast"
    prefix = fast.pinned_tools()
    env = verify.environment(producer, prefix)
    lean = verify.lean_command(prefix, memory)

    publication = json.loads((producer / "proof-input.json").read_bytes())
    publication["revision"]["schema"] = "changed-schema"
    changed = work / "changed-revision.json"
    changed.write_text(json.dumps(publication))
    result = run_proof_worker([*lean, "--run", verify.CAPTURE, "capture", changed,
                               args.target_triple, args.data_layout, "program"],
                              cwd=producer, env=env, timeout=args.timeout, capture_output=True, text=True)
    require(result.returncode != 0 and "different complete function revision" in result.stderr,
            "an altered revision field must fail independent capture even with identical wire and LLVM")
    print("changed revision schema rejected by Lean", flush=True)

    def export(label, text):
        (producer / "Certificate.lean").write_text(text)
        run_proof_worker([*lean, "-DwarningAsError=true", "-o", "Certificate.olean", "Certificate.lean"],
                       cwd=producer, env=env, timeout=args.timeout, check=True, stdout=subprocess.DEVNULL)
        target = work / (label + ".ndjson")
        with target.open("xb") as out:
            run_proof_worker([prefix / "bin/leanexport", "Certificate", "--", *roots, verify.THEOREM],
                           cwd=producer, env=env, timeout=args.timeout, check=True, stdout=out)
        return target

    alt = export("alternative", verify.certificate("id (α := obligation) (" + verify.PROOF + ")"))
    alternative, _ = check("alternative-proof", "fast", candidate=alt)
    replayed, _ = check("official-alternative", "official", candidate=alt)
    require(replayed["official_replay"] and alternative["certificate"] == replayed["certificate"],
            "the external proof must also pass the fresh official kernel")
    require(alternative["certificate"]["sha256"] != generated["certificate"]["sha256"],
            "the alternate proof must actually have a different export")
    require(all(p["phase"] != "proof" for p in alternative["phases"]), "verifier elaborated a supplied proof")
    other = export("other", verify.certificate().replace("theorem checked : obligation := " + verify.PROOF,
                                                         "theorem checked : True := True.intro"))
    check("other-statement", "fast", candidate=other, rejection="unexpected declaration or proof subject")
    other.unlink()
    # Exercise the checker on a well-formed export with the correct subject but
    # an ill-typed witness. Its declaration references a valid expression index.
    with alt.open("rb") as src, (work / "invalid-term.ndjson").open("xb") as dst:
        for line in src:
            if line.startswith(b'{"thm"') and src.peek(1) == b"":
                row = json.loads(line)
                row["thm"]["value"] = row["thm"]["type"]
                line = (json.dumps(row, separators=(",", ":")) + "\n").encode()
            dst.write(line)
    rejected, _ = check("invalid-term", "fast", candidate=work / "invalid-term.ndjson", rejection="nanoda")
    (work / "invalid-term.ndjson").unlink()
    worker = rejected["phases"][-1]
    require(worker["phase"] == "nanoda" and worker["exit_code"] > 0 and not worker["timed_out"],
            "the independent checker must reject the invalid proof itself")

    # Keep the capture graph, revision and target identical, then change one
    # SSA operand in the independently supplied bytes used by the proof.
    preview = (producer / "preview.ll").read_bytes()
    old = b"call ptr @vastitas_int_add_v1(ptr %b0v1, ptr %b0v0)"
    require(preview.count(old) == 1, "expected one boxed addition")
    changed_call = old.replace(b"%b0v1", b"%b0v0")
    changed = preview.replace(old, changed_call)
    revision = published_revision(producer)
    model = json.loads((producer / "capture.stdout").read_bytes())
    sources = verify.read_sources(revision["input"], source, [source.name])

    def reject_obligation(label, data, inputs, diagnostic, failing):
        """Compile the authority modules in order; the module `failing`, or the
        module whose text contains it, must be the first to fail."""
        altered = work / label
        altered.mkdir()
        modules = list(verify.authority_modules(revision, model, args.target_triple, args.data_layout, data, inputs))
        require([name for name, _ in modules] == ["LLVMSignatures", "LLVMTables", "LLVMLines0", "Authority"],
                "single-file mutation must use line and authority modules")
        for path in producer.glob("Source*.olean"):
            os.link(path, altered / path.name)
        env = verify.environment(altered, prefix)
        for name, text in [*modules, ("Certificate", verify.certificate())]:
            (altered / f"{name}.lean").write_text(text)
            warnings = ["-DwarningAsError=true"] if name == "Certificate" else []
            result = run_proof_worker([*lean, *warnings, "-o", f"{name}.olean", f"{name}.lean"], cwd=altered,
                                      env=env, timeout=args.timeout, capture_output=True, text=True)
            if name == failing or failing in text:
                break
            result.check_returncode()
        require(result.returncode != 0 and diagnostic in result.stdout, f"{label} must fail its proof in {name}")
        print(f"{label} rejected by Lean in {name}", flush=True)

    # The kernel compares the printed lines of each chunk of functions (#1061).
    require(changed.count(changed_call) == 1, "expected one changed boxed addition")
    reject_obligation("one-changed-LLVM-byte", changed, sources, "printedChunk", changed_call.decode())
    # A changed terminator must survive the literal fallback of flow_lines%
    # and fail the same printer equation as a changed operand (#1069).
    constant = b'@c3_0_2 = private constant [2 x i8] c"3\\00"'
    require(preview.count(constant) == 1, "expected one boxed divisor")
    altered = constant.replace(b"\\00", b"\\01")
    reject_obligation("changed-constant-terminator", preview.replace(constant, altered), sources,
                      "printedChunk", verify.official.lean_string(altered.decode()))
    [(path, offset, source_text)] = sources.files
    reject_obligation("substituted-physical-source", preview,
                      sources._replace(files=[(path, offset, source_text + " ")]), "PhysicalSources.layout", "Authority")
    owner, name, version, dependencies = sources.graph.packages[0]
    changed_graph = sources.graph._replace(packages=[(owner, name, version + "1", dependencies)])
    reject_obligation("substituted-package-version", preview, sources._replace(graph=changed_graph),
                      "CertificatePackages.read", "Authority")
    # Appending a source comment preserves every LLVM byte while changing the revision.
    with source.open("ab") as out:
        out.write(b"\n// different source revision\n")
    stale, _ = check("stale-revision", "fast", candidate=alt, rejection="declaration environment differs")
    require(stale["llvm_sha256"] == official["llvm_sha256"] and stale["revision_sha256"] != official["revision_sha256"],
            "stale-source control must preserve exactly the emitted bytes")

    alt.unlink()
    singleton = (verify.ROOT / "llvm/fixtures/SingletonPower.vast").read_bytes()
    comment = "// λ界🪐 ".encode() + b"ab" * 600 + b" endA\n"
    source.write_bytes(singleton + comment)
    single, _ = check("singleton", "official")
    single_dir = work / "singleton"
    replay, _ = check("singleton-fast", "fast", candidate=single_dir / "sealed.ndjson")
    require(single["functions"] == 1 and int(single["integer_result"]) == 3**256 // 7
            and single["certificate"] == replay["certificate"],
            "the single-function runtime certificate must cover the full quotient in both modes")
    require((single_dir / "preview.ll").read_bytes() == (verify.ROOT / "llvm/src/singleton-power.ll").read_bytes(),
            "single-function certificate differs from the retained LLVM module")
    source.write_bytes(singleton + comment.replace(b"endA", b"endB"))
    stale, _ = check("singleton-stale", "fast", candidate=single_dir / "sealed.ndjson",
                     rejection="declaration environment differs")
    require(single["llvm_sha256"] == stale["llvm_sha256"] and single["revision_sha256"] != stale["revision_sha256"],
            "changing the last source chunk must preserve the module and invalidate its certificate")


PROGRAM_ENDPOINT = "execution model and complete LLVM bytes"


def check_finite_program(work, args, check):
    """Both modes replay one certificate of a program with finite tables. The
    kernel rejects a changed LLVM byte, table row, integer result or register,
    each in the module that states it."""
    package = work / "finite"
    package.mkdir()
    (package / "main.vast").write_bytes((verify.ROOT / "llvm/fixtures/StructuredLookup.vast").read_bytes())
    args.source = None
    args.manifest_path = package / "Vastitas.toml"
    args.manifest_path.write_text('[package]\nname = "structured_lookup"\nversion = "0.1.0"\n'
                                  'edition = "2026"\nroot = "main.vast"\n')
    generated, _ = check("finite-fast", "fast", keep_authority=True)
    producer = work / "finite-fast"
    replay, _ = check("finite-official", "official", candidate=producer / "sealed.ndjson")
    require(generated["integer_result"] == "42" and generated["functions"] == 4
            and generated["endpoint"] == PROGRAM_ENDPOINT
            and replay["official_replay"] and replay["certificate"] == generated["certificate"],
            "both modes must replay the same finite certificate")
    (producer / "sealed.ndjson").unlink()

    revision, model, data, reject = kernel_rejections(work, args, producer, verify.program_helper_modules)

    old = b"@vq_t0 = private unnamed_addr constant ["
    require(data.count(old) == 1, "expected one definition of the first table")
    reject("finite-changed-byte", data.replace(old, old.replace(b"private", b"privacy")), model, "LLVMTables0",
           "printedTables0")
    changed = deepcopy(model)
    rows = changed["tables"][0][1]
    require(rows[0] != rows[1], "expected two different rows")
    rows[0], rows[1] = rows[1], rows[0]
    reject("finite-changed-row", data, changed, "LLVMTables0", "printedTables0")
    reject("finite-changed-result", data, {**model, "value": "43"}, "FlowEvaluation")
    # Read a register that no instruction defines. The module and its bytes agree.
    changed = deepcopy(model)
    used, = (op for f in changed["functions"] for b in f["blocks"] for op in b["ops"] if op[0] == "or")
    old = f"or i32 %b0v{used[1]}, %b0v{used[2]}\n".encode()
    require(data.count(old) == 1, "expected one disjunction")
    used[2] = 99
    reject("finite-undefined-register", data.replace(old, f"or i32 %b0v{used[1]}, %b0v99\n".encode()), changed,
           "LLVMLines0", "validChunk0")


def check_entry_programs(work, args, check):
    """Both modes replay one certificate for a program that returns a literal
    status and one for the call of an assembled Bool method. The kernel rejects
    a changed LLVM byte, integer result, status or selected method. A changed
    module that agrees with its bytes fails in the evaluation of its entry."""
    for name, fixture, value, functions in (("folded_arithmetic", "FoldedArithmetic", "10", 1),
                                            ("assembled_bool", "AssembledBool", "42", 3)):
        package = work / name
        package.mkdir()
        (package / "main.vast").write_bytes((verify.ROOT / f"llvm/fixtures/{fixture}.vast").read_bytes())
        args.source = None
        args.manifest_path = package / "Vastitas.toml"
        args.manifest_path.write_text(f'[package]\nname = "{name}"\nversion = "0.1.0"\n'
                                      'edition = "2026"\nroot = "main.vast"\n')
        generated, _ = check(f"{name}-fast", "fast", keep_authority=True)
        producer = work / f"{name}-fast"
        replay, _ = check(f"{name}-official", "official", candidate=producer / "sealed.ndjson")
        require(generated["integer_result"] == value and generated["functions"] == functions
                and generated["endpoint"] == PROGRAM_ENDPOINT
                and replay["official_replay"] and replay["certificate"] == generated["certificate"],
                f"both modes must replay the same {name} certificate")
        (producer / "sealed.ndjson").unlink()

        revision, model, data, reject = kernel_rejections(work, args, producer, verify.program_helper_modules)
        entry, other = model["entry"], str(int(value) + 1)
        old = f"call i32 @vq_f{entry}()".encode()
        require(data.count(old) == 1, "expected one call of the entry")
        reject(f"{name}-changed-byte", data.replace(old, f"call i32 @vq_f{entry + 1}()".encode()), model,
               "Authority", "linesChecked")
        reject(f"{name}-changed-result", data, {**model, "value": other}, "FlowEvaluation")
        changed = deepcopy(model)
        if functions == 1:
            status, = (op for b in changed["functions"][entry]["blocks"] for op in b["ops"])
            old = f"sub i32 {value}, 0 ; status {value}\n".encode()
            require(status == ["status", value] and data.count(old) == 1, "expected one literal status")
            reject(f"{name}-changed-status", data.replace(old, f"sub i32 {other}, 0 ; status {value}\n".encode()),
                   model, "LLVMLines0", "printedChunk0")
            status[1] = other
            altered = data.replace(old, f"sub i32 {other}, 0 ; status {other}\n".encode())
        else:
            # The constant sibling instead of the selected method.
            call, = (op for b in changed["functions"][entry]["blocks"] for op in b["ops"] if op[0] == "invoke")
            sibling, = {*range(functions)} - {entry, call[1]}
            old = f"call i32 @vq_f{call[1]}(".encode()
            require(data.count(old) == 1, "expected one call of the selected method")
            altered = data.replace(old, f"call i32 @vq_f{sibling}(".encode())
            call[1] = sibling
            reject(f"{name}-changed-selection", data, changed, "LLVMLines0", "printedChunk0")
        reject(f"{name}-other-program", altered, changed, "FlowEvaluation")


# The libraries of the library suite: the package name, the fixture, the
# numbers of functions and tables, and the runtime interface.
LIBRARIES = (
    ("boxed_arithmetic", "llvm/fixtures/BoxedArithmetic.vast", 1, 0, "boxed integer shim v1"),
    ("closure_unit", "llvm/fixtures/ClosureUnit.vast", 1, 1, "no runtime calls"),
    ("s3_composition", "llvm/fixtures/S3Composition.vast", 1, 1, "no runtime calls"),
    ("call_comparison", "experiments/compiler_validation/llvm/CallComparison.vast", 2, 1, "no runtime calls"),
)


def check_library_programs(work, args, check):
    """Both modes replay one certificate for each library: boxed exact
    arithmetic, a unary and a binary table lookup, and a call to a table
    lookup. A library has no `main` and no integer result. The kernel rejects a
    changed LLVM byte, step, result, exported name and table row, each in the
    module that states it."""
    for name, fixture, functions, tables, runtime in LIBRARIES:
        package = work / name
        package.mkdir()
        (package / "main.vast").write_bytes((verify.ROOT / fixture).read_bytes())
        args.source = None
        args.manifest_path = package / "Vastitas.toml"
        args.manifest_path.write_text(f'[package]\nname = "{name}"\nversion = "0.1.0"\n'
                                      'edition = "2026"\nroot = "main.vast"\n')
        generated, _ = check(f"{name}-fast", "fast", keep_authority=True)
        producer = work / f"{name}-fast"
        replay, _ = check(f"{name}-official", "official", candidate=producer / "sealed.ndjson")
        require(generated["integer_result"] is None and generated["functions"] == functions
                and generated["endpoint"] == PROGRAM_ENDPOINT and generated["runtime_abi"] == runtime
                and replay["official_replay"] and replay["certificate"] == generated["certificate"],
                f"both modes must replay the same {name} certificate")
        (producer / "sealed.ndjson").unlink()

        revision, model, data, reject = kernel_rejections(work, args, producer, verify.program_helper_modules)
        require(model["kind"] == "library" and model["entry"] is None and model["value"] is None
                and len(model["tables"]) == tables, f"expected the library {name}")
        exported, = (i for i, f in enumerate(model["functions"]) if f.get("exported") == model["functions"][-1]["exported"])
        old = f" @vq_f{exported}(".encode()
        define, = (line for line in data.split(b"\n") if line.startswith(b"define ") and old in line
                   and not line.startswith(b"define internal "))
        reject(f"{name}-changed-byte", data.replace(define, define.replace(b"define ", b"define weak "), 1), model,
               "LLVMLines0", "printedChunk0")
        changed = deepcopy(model)
        changed["functions"][exported]["exported"] += "x"
        reject(f"{name}-changed-name", data, changed, "LLVMLines0", "printedChunk0")
        if tables:
            changed = deepcopy(model)
            rows = changed["tables"][0][1]
            rows[0] = rows[0] + 1 if rows[0] == 0 else rows[0] - 1
            reject(f"{name}-changed-row", data, changed, "LLVMTables0", "printedTables0")
        else:
            # A subtraction in place of the final addition, and another
            # result slot.
            changed = deepcopy(model)
            block = changed["functions"][exported]["blocks"][0]
            require(block["ops"][-1] == ["apply", "int_add", [4, 4]], "expected the final addition")
            block["ops"][-1][1] = "int_sub"
            reject(f"{name}-changed-step", data, changed, "LLVMLines0", "printedChunk0")
            changed = deepcopy(model)
            changed["functions"][exported]["blocks"][0]["exit"][1] -= 1
            reject(f"{name}-changed-slot", data, changed, "LLVMLines0", "printedChunk0")


def kernel_rejections(work, args, producer, helper_modules):
    """The revision, model and LLVM bytes of the producer, and a check that the
    kernel rejects a changed subject in the named module."""
    prefix = fast.pinned_tools()
    lean = verify.lean_command(prefix, args.memory)
    revision = published_revision(producer)
    model = json.loads((producer / "capture.stdout").read_bytes())
    data = (producer / "preview.ll").read_bytes()
    sources = verify.read_sources(revision["input"], args.manifest_path.resolve(strict=True), None)

    def reject(label, data, model, failing, diagnostic="decide"):
        # Regenerate the subject from the changed input and let the kernel decide.
        altered = work / label
        altered.mkdir()
        for path in producer.glob("Source*.olean"):
            os.link(path, altered / path.name)
        env = verify.environment(altered, prefix)
        modules = [*verify.authority_modules(revision, model, args.target_triple, args.data_layout, data, sources),
                   *((module, text) for _, module, text in helper_modules(model))]
        for name, text in modules:
            (altered / f"{name}.lean").write_text(text)
            result = run_proof_worker([*lean, "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"],
                                      cwd=altered, env=env, timeout=args.timeout, capture_output=True, text=True)
            if result.returncode != 0:
                require(name == failing and diagnostic in result.stdout,
                        f"{label}: {name} failed instead of {failing}: {result.stdout[:600]}")
                print(f"{label} rejected by the kernel in {name}", flush=True)
                shutil.rmtree(altered)
                return
        raise ValueError(f"{label} must fail its proof")

    return revision, model, data, reject


def check_storage_program(work, args, check):
    """Both modes replay one certificate of a storage program. The kernel
    rejects a changed LLVM byte of a call test, a changed payload, a changed
    integer result and an ignored failure whose lines match the changed bytes."""
    package = work / "storage"
    shutil.copytree(verify.ROOT / "examples/packages/storage/payloads", package)
    args.source = None
    args.manifest_path = package / "Vastitas.toml"
    generated, _ = check("storage-fast", "fast", keep_authority=True)
    producer = work / "storage-fast"
    replay, _ = check("storage-official", "official", candidate=producer / "sealed.ndjson")
    require(generated["integer_result"] == "0" and generated["functions"] == 1
            and generated["endpoint"] == PROGRAM_ENDPOINT
            and replay["official_replay"] and replay["certificate"] == generated["certificate"],
            "both modes must replay the same storage certificate")
    (producer / "sealed.ndjson").unlink()

    revision, model, data, reject = kernel_rejections(work, args, producer, verify.program_helper_modules)
    blocks = model["functions"][model["entry"]]["blocks"]
    stop = len(blocks) - 1
    calls = [i for i, block in enumerate(blocks) if block["exit"][0] == "invoke"]
    require(len(calls) > 1 and blocks[stop]["exit"] == ["fail"]
            and all(blocks[i]["exit"][5:] == [[i + 1, []], [stop, []]] for i in calls),
            "expected a straight call schedule with one failure exit")

    def edited(*pairs):
        text = data
        for old, new in pairs:
            require(text.count(old) == 1, f"expected {old!r} once")
            text = text.replace(old, new)
        return text

    reject("storage-changed-byte", edited((b"%done0 = icmp eq i32 %status0, 0", b"%done0 = icmp ne i32 %status0, 0")),
           model, "LLVMLines0", "printedChunk0")
    changed = deepcopy(model)
    fill = next(b["exit"] for b in changed["functions"][model["entry"]]["blocks"] if b["exit"][:2] == ["invoke", "fill"])
    fill[2][-2] += 1
    reject("storage-changed-payload", data, changed, "LLVMLines0", "printedChunk0")
    # The place of an `expect` is a part of its report, and the module prints it.
    changed = deepcopy(model)
    place = next(b["exit"] for b in changed["functions"][model["entry"]]["blocks"] if b["exit"][:2] == ["invoke", "expect"])[4][0]
    place[0] += 1
    reject("storage-changed-place", data, changed, "LLVMLines0", "printedChunk0")
    reject("storage-changed-result", data, {**model, "value": "43"}, "FlowEvaluation")
    # The failure edge of the first call goes on to the second one. The edited
    # bytes print this model, and its check fails.
    changed = deepcopy(model)
    changed["functions"][model["entry"]]["blocks"][0]["exit"][6] = [1, []]
    ignored = edited((f"label %e0_1, label %e0_{stop}\n".encode(), b"label %e0_1, label %e0_1\n"),
                     (f"e0_{stop}:\n  br label %b{stop}\n".encode(), b"e0_1:\n  br label %b1\n"))
    reject("storage-ignored-failure", ignored, changed, "LLVMLines0", "validChunk0")


def write_padded_source(path, program, size, *, comment=b"//", suffix=b"", seed=None):
    payload_size = size - len(program) - len(suffix) - len(comment) - 1
    require(payload_size >= 0, "qualification source is too small")
    with path.open("wb") as stream:
        stream.write(program)
        stream.write(comment)
        if seed is None:
            pattern = "λ界🪐0123456789abcdef".encode()
            copies, tail = divmod(payload_size, len(pattern))
            blocks, remainder = divmod(copies, 4096)
            block = pattern * 4096
            for _ in range(blocks):
                stream.write(block)
            stream.write(pattern * remainder + b"x" * tail)
        else:
            data = random.Random(seed)
            for offset in range(0, payload_size, 64 * 1024):
                chunk_size = min(payload_size - offset, 64 * 1024)
                chunk = b64encode(data.randbytes((chunk_size * 3 + 3) // 4))
                stream.write(chunk[:chunk_size])
        stream.write(b"\n")
        stream.write(suffix)
    require(path.stat().st_size == size, "qualification source byte count differs")


def dependency_files(work, main, helper, metadata):
    dep = work / "dep"
    dep.mkdir()
    manifest = work / "Vastitas.toml"
    manifest.write_text(metadata.replace('"dep"', '"app"') + '[dependencies]\ndep={path="dep"}\n')
    (work / "main.vast").write_text(main)
    (dep / "main.vast").write_text("pub mod units;\n")
    unit = dep / "units.vast"
    unit.write_text(helper)
    dep_manifest = dep / "Vastitas.toml"
    dep_manifest.write_text(metadata)
    return manifest, dep_manifest, unit


def check_file_sample(work, check, metric, size, count, reference, *, inspect_official=None):
    label = f"{metric}-{size}"
    official, _ = check(label, "official", keep_authority=inspect_official is not None)
    generated = work / label
    if inspect_official is not None:
        inspect_official(generated)
    peer, _ = check(label + "-fast", "fast", candidate=generated / "sealed.ndjson")
    require(official["certificate"] == peer["certificate"], "verifiers read different exports")
    require(official["integer_result"] == peer["integer_result"], "verifiers report different integer results")
    for name, report, directory in [("official", official, generated), ("fast", peer, work / (label + "-fast"))]:
        require(report["physical_inputs"] == count and (directory / "preview.ll").read_bytes() == reference,
                "file count or reference module differs")
        phases = [*report["phases"], *report["authority_closure"]["export_measurements"]]
        largest = max(phases, key=lambda phase: phase["peak_rss_bytes"])
        worker = "official_export" if name == "official" else "nanoda"
        replay = next(p for p in report["phases"] if p["phase"] == worker)
        print(f"{name} {metric}={size} took {report['wall_seconds']:.1f}s, "
              f"{worker} replay took {replay['wall_seconds']:.1f}s at {replay['peak_rss_bytes'] / 2**20:.1f} MiB, "
              f"{largest['phase']} peaked at {largest['peak_rss_bytes'] / 2**20:.1f} MiB, "
              f"{report['certificate']['bytes']} certificate bytes, "
              f"{report['private_file_bytes_at_seal']} private bytes at seal", flush=True)
        shutil.rmtree(directory)
    return official["integer_result"]


def reject_oversized_file(work, path, command, args):
    with path.open("r+b") as stream:
        limit = stream.seek(0, os.SEEK_END)
        require(limit == 16 * 1024**2, "expected a file at the protocol limit")
        stream.write(b" ")
        stream.flush()
        try:
            for mode in ("--llvm-proof-input", "--llvm-preview"):
                request = [*command, mode, "--target-triple", args.target_triple, "--data-layout", args.data_layout]
                result = subprocess.run(request, cwd=work, capture_output=True, timeout=args.timeout)
                require(result.returncode != 0 and not result.stdout and b"E_LIMIT" in result.stderr,
                        f"{path.name} {mode}: expected E_LIMIT before publishing any bytes")
        finally:
            stream.truncate(limit)


MANIFEST_HEADER = b'[package]\n'
MANIFEST_FIELDS = b'name="boxed_pairs"\nversion="0.1.0"\nedition="2026"\nroot="main.vast"\n'


def check_manifest_scale(work, args, check, sizes):
    args.source.write_bytes((verify.ROOT / "llvm/fixtures/ComparisonMethod.vast").read_bytes())
    args.source = None
    args.manifest_path = work / "Vastitas.toml"
    reference = (verify.ROOT / "llvm/src/assembled-comparison.ll").read_bytes()
    for size in sizes:
        write_padded_source(args.manifest_path, MANIFEST_HEADER, size, comment=b"#", suffix=MANIFEST_FIELDS)
        result = check_file_sample(work, check, "manifest-bytes", size, 2, reference)
        require(result == "42", "the physical manifest must select the same program")
        if size == 16 * 1024**2:
            reject_oversized_file(work, args.manifest_path, [args.frontend, "check", "--manifest-path",
                                                           args.manifest_path.name], args)


def check_dependency_scale(work, args, check, sizes):
    args.manifest_path, manifest, unit = dependency_files(
        work, "pub fn main() -> Int { dep::units::helper(21) }\n", DEPENDENCY_UNIT, DEPENDENCY_MANIFEST)
    args.source = None
    command = [args.frontend, "check", "--manifest-path", args.manifest_path.name]
    reference = subprocess.check_output([*command, "--llvm-preview", "--target-triple", args.target_triple,
                                         "--data-layout", args.data_layout], cwd=work, timeout=args.timeout)
    for size in sizes:
        write_padded_source(manifest, DEPENDENCY_MANIFEST.encode(), size, comment=b"#")
        write_padded_source(unit, DEPENDENCY_UNIT.encode(), size)
        result = check_file_sample(work, check, "dependency-file-bytes", size, 5, reference)
        require(result == "42", "expected 42 from the dependency helper")
        if size == 16 * 1024**2:
            for path in (manifest, unit):
                reject_oversized_file(work, path, command, args)
            print("dependency manifest and module size limits enforced", flush=True)


def write_package_chain(work, depth):
    """The root calls the shared leaf, then discovers it again through the longer chain."""
    leaf = work / "leaf"
    leaf.mkdir(exist_ok=True)
    (leaf / "Vastitas.toml").write_text(DEPENDENCY_MANIFEST.replace('"dep"', '"leaf"'))
    (leaf / "main.vast").write_text(DEPENDENCY_UNIT)
    target = leaf
    for index in range(depth - 2, 0, -1):
        directory = work / f"link{index}"
        directory.mkdir(exist_ok=True)
        metadata = DEPENDENCY_MANIFEST.replace('"dep"', f'"link{index}"')
        (directory / "Vastitas.toml").write_text(metadata + f'[dependencies]\nnext={{path="../{target.name}"}}\n')
        (directory / "main.vast").write_text("// Intermediate dependency.\n")
        target = directory
    metadata = DEPENDENCY_MANIFEST.replace('"dep"', '"app"') + '[dependencies]\nleaf={path="leaf"}\n'
    if target != leaf:
        metadata += f'via={{path="{target.name}"}}\n'
    (work / "Vastitas.toml").write_text(metadata)
    (work / "main.vast").write_text("pub fn main() -> Int { leaf::helper(21) }\n")


def write_package_width(work, width):
    """The root calls one leaf and names every other direct dependency in its manifest."""
    write_package_chain(work, 2)
    with (work / "Vastitas.toml").open("a", encoding="utf-8") as root:
        for index in range(1, width):
            name = f"sibling{index}"
            sibling = work / name
            sibling.mkdir(exist_ok=True)
            (sibling / "Vastitas.toml").write_text(DEPENDENCY_MANIFEST.replace('"dep"', f'"{name}"'))
            (sibling / "main.vast").write_text("// Unused sibling.\n")
            if index == width - 1:
                root.write(f'[dependencies."{name}"]\npath="{name}"\n')
            elif index % 2:
                root.write(f'{name}.path="{name}"\n')
            else:
                root.write(f'{name}={{path="{name}"}}\n')


def check_package_widths(work, args, check, widths):
    args.source = None
    args.manifest_path = work / "Vastitas.toml"
    command = [args.frontend, "check", "--manifest-path", args.manifest_path.name]
    target = ["--target-triple", args.target_triple, "--data-layout", args.data_layout]
    write_package_width(work, 1)
    reference = subprocess.check_output([*command, "--llvm-preview", *target], cwd=work, timeout=args.timeout)
    for width in widths:
        write_package_width(work, width)
        result = check_file_sample(work, check, "package-width", width, 2 * (width + 1), reference)
        require(result == "42", "unused dependencies changed the result of the selected leaf")
    if 2 * (widths[-1] + 1) == verify.MAX_PHYSICAL_INPUTS:
        write_package_width(work, widths[-1] + 1)
        for mode in ("--llvm-proof-input", "--llvm-preview"):
            beyond = subprocess.run([*command, mode, *target], cwd=work, timeout=args.timeout, capture_output=True)
            require(beyond.returncode != 0 and not beyond.stdout and b"E_LIMIT" in beyond.stderr,
                    "a dependency exceeding the physical file limit must fail before publication")


def check_package_depths(work, args, check, depths):
    args.source = None
    args.manifest_path = work / "Vastitas.toml"
    command = [args.frontend, "check", "--manifest-path", args.manifest_path.name]
    target = ["--target-triple", args.target_triple, "--data-layout", args.data_layout]
    write_package_chain(work, 2)
    reference = subprocess.check_output([*command, "--llvm-preview", *target], cwd=work, timeout=args.timeout)
    for depth in depths:
        write_package_chain(work, depth)
        leaf = work / "leaf" / "Vastitas.toml"
        if args.require_source_program:
            leaf.write_bytes(b"# resource indexed\n" + leaf.read_bytes())

        def inspect(directory):
            if depth == depths[-1] and depth > source_decode.INLINE_PACKAGES:
                check_empty_package_substitutions(directory, args)
            if depth == depths[0] and args.require_source_program:
                check_manifest_graph_controls(directory, args)
                original = leaf.read_bytes()
                try:
                    leaf.write_bytes(original + b"# changed dependency manifest\n")
                    stale, _ = check("stale-public-dependency", "fast", candidate=directory / "sealed.ndjson",
                                     rejection="declaration environment differs")
                    require(stale["llvm_sha256"] == verify.official.digest(reference),
                            "editing a dependency comment changed the LLVM bytes")
                finally:
                    leaf.write_bytes(original)

        controls = (depth == depths[-1] and depth > source_decode.INLINE_PACKAGES
                    or depth == depths[0] and args.require_source_program)
        result = check_file_sample(work, check, "package-depth", depth, 2 * depth, reference,
                                   inspect_official=inspect if controls else None)
        require(result == "42", "expected the result of the shared leaf's helper")
    if depths[-1] == PACKAGE_NESTING:
        write_package_chain(work, PACKAGE_NESTING + 1)
        result = subprocess.run([*command, "--llvm-proof-input", *target], cwd=work, timeout=args.timeout,
                                capture_output=True)
        require(result.returncode != 0 and not result.stdout and
                f"E_LIMIT: package dependency nesting exceeds {PACKAGE_NESTING}".encode() in result.stderr,
                "a too-deep path to an already loaded dependency must fail before publishing proof input")
        print("shared dependency nesting limit enforced", flush=True)


def check_manifest_graph_controls(directory, args):
    body = """import SourceProgram
open VastitasProof VastitasOracle.CertificatePublicSource
example : ManifestLookup.byPath Source.packageResult0.val.id.source =
    ManifestLookup.byPath Source.packageResult1.val.id.source := by with_unfolding_all rfl
example : MetadataMatches sources Source.packageResult0.val := metadata1
"""
    reject_lean_control(directory, args, "WrongManifest.lean", body, "substituted package manifest",
                        "WrongManifest.lean:4:", "WrongManifest.lean:5:")
    for trace in sorted(directory.glob("manifest[0-9]*.jsonl")):
        with trace.open() as stream:
            start = json.loads(next(stream))
            for step, line in enumerate(stream, 1):
                row = json.loads(line)
                dependency = row.get("cursor", {}).get("dependency")
                if dependency is not None and dependency[1] is not None:
                    namespace = "Manifest" + trace.stem.removeprefix("manifest")
                    body = f"""import SourceProgram
open VastitasKernel.ManifestMetadata VastitasProof.{namespace}
def dropped : Cursor := {{s{step} with decls := {{}}}}
example : Cursor.step physical s{step-1} ⟨{start}⟩ = some (.yield dropped, ⟨{row["stop"]}⟩) := by
  rw [step{step}]; rfl
"""
                    reject_lean_control(directory, args, "DroppedDependency.lean", body,
                                        "manifest step that drops a dependency", "DroppedDependency.lean:5:", "rfl")
                    return
                start = row["stop"]
    raise ValueError("missing dependency cursor transition")


def check_empty_package_substitutions(directory, args):
    packages = published_revision(directory)["input"]["packages"]
    package, = (p for p in packages if p["name"] == "link1")
    value, equation = source_decode.empty_package_witness(package)
    changed_span = deepcopy(package)
    changed_span["modules"][0]["span"]["end"] += 1
    changed_alias = deepcopy(package)
    changed_alias["dependencies"][0]["alias"] += "_changed"
    for label, altered in [("Span", changed_span), ("Alias", changed_alias)]:
        body = source_decode.module(source_decode.ORACLE, f"""def changed : Json := {verify.official.json_term(altered)}
def original : Package := {value}
example : Wire.package changed = .ok original := {equation}""")
        reject_lean_control(directory, args, f"StaleRoot{label}.lean", body,
                            f"empty root witness with changed {label.lower()}", "rfl")


def check_public_source_controls(work, args, check):
    # The ordinary stage proof covers the very same wire and LLVM bytes.
    args.require_source_program = False
    check("stage-only", "official")
    args.require_source_program = True
    check("missing-source-proof", "fast", candidate=work / "stage-only" / "sealed.ndjson",
          rejection="declaration environment differs")
    for word in ("resource", "indexed"):
        before = len(word) // 2
        text = "z" * (128 - before) + word + "z" * (128 - len(word) + before)
        (_, body), = verify.source_program.text_modules({text: 0})
        reject_lean_control(work, args, f"Crossing{word}.lean", body, f"{word} crossing the text join", "decide")
    width = verify.source_program.TEXT_CHARS_PER_LEAF
    large = "z" * (width - 4) + "resource" + "z" * verify.INLINE_TEXT_CHARS
    generated, = verify.sized_text_batches({large: "physical"}, {large: 0})
    reject_lean_control(work, args, "CrossingPhysicalText.lean", f"""import VastitasOracle.CertificatePublicSource
namespace VastitasProof
open VastitasKernel
set_option maxRecDepth 65536
{generated}
end VastitasProof
""", "shared extent and scan witness with a trigger crossing the join", "decide")
    original = args.source
    args.source = work / "branch.vast"
    args.source.write_text("fn choose(flag: Bool, left: Int, right: Int) -> Int {\n"
                           "    if flag { left } else { right }\n}\n"
                           "fn main() -> Int { choose(true, 340282366920938463463374607431768211499, -19) }\n")
    official, _ = check("source-branch", "official")
    branch = work / "source-branch"
    peer, _ = check("source-branch-fast", "fast", candidate=branch / "sealed.ndjson")
    require(json.loads((branch / "capture.stdout").read_bytes())["kind"] == "flow"
            and official["integer_result"] == str(2**128 + 43)
            and official["certificate"] == peer["certificate"],
            "the public source proof must cover the chosen branch and its complete flow certificate")
    args.source = original
    library = work / "source-library.vast"
    args.lib = [library]
    library.write_text("// first physical library\n")
    check("source-library", "official")
    certificate = work / "source-library" / "sealed.ndjson"
    check("source-library-fast", "fast", candidate=certificate)
    library.write_text("// other physical library\n")
    check("changed-source-library", "fast", candidate=certificate, rejection="declaration environment differs")
    # A trigger moves the library from the piecewise proof to a kernel scan of its text.
    library.write_text("// indexed\n")
    scanned, _ = check("library-with-trigger", "official")
    directory = work / "library-with-trigger"
    peer, _ = check("library-with-trigger-fast", "fast", candidate=directory / "sealed.ndjson")
    require((directory / "Scan2.lean").is_file() and scanned["certificate"] == peer["certificate"],
            "the kernel must scan the library with a trigger in both modes")
    # The texts with a trigger share one budget, checked before any proof.
    budget = verify.source_program.SCANNED_BYTES
    library.write_text("// indexed\n//" + "x" * (budget - 12))
    check("library-beyond-scan-budget", "official", rejection=f"scans at most {budget} bytes of texts")
    # A comment longer than a segment is one scan step, so no trace can split it.
    segment = verify.source_program.SCAN_SEGMENT_BYTES
    library.write_text("// indexed\n" + "//" + "x" * segment + "\nfn later(x: Int) -> Int { x }\n")
    check("library-long-scan-step", "official", rejection=f"scans at most {segment} bytes in one segment")
    args.lib = []
    check_scan_segment_controls(work, args)


def check_scan_segment_controls(work, args):
    """The capture's segment trace of a scanned text chains to the public scan,
    and Lean rejects a forged boundary, an extra step, a skipped boundary and
    an early end."""
    text = "// indexed\n" + "".join(f"fn f{i}(x: Int) -> Int {{ x }}\n" for i in range(120))
    (work / "segments.txt").write_text(text)
    prefix = fast.pinned_lean()
    lean, env = verify.lean_command(prefix, args.memory), verify.environment(work, prefix)
    traced = run_proof_worker([*lean, "--run", str(verify.CAPTURE), "trace", "scan", "segments.txt", "0",
                               "segments.jsonl"], cwd=work, env=env, timeout=args.timeout, capture_output=True,
                              text=True)
    require(traced.returncode == 0, "segment trace failed: " + traced.stderr[:1200])
    counts = [json.loads(line)["steps"] for line in (work / "segments.jsonl").read_text().splitlines()]
    require(len(counts) >= 3, "the segment control needs three segments")
    binding, reader = verify.source_program.scanned_reader(text)
    lines = ["import VastitasOracle.CertificatePublicSource", "import VastitasOracle.ManifestCursor",
             "set_option maxRecDepth 65536",
             "open VastitasKernel VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor "
             "VastitasOracle.CertificatePublicSource VastitasOracle.ScanSegments",
             f"abbrev physical : String := {binding}", *reader, "abbrev file : SourceText.File := ⟨input, 0⟩",
             *verify.source_program.scan_segments(work / "segments.jsonl", len(text.encode())),
             "theorem skip {p : ResourceSource.Program} {path : ByteArray} : CanSkip p ⟨path, 0, physical⟩ :=",
             "  segmentedCanSkip reader ends0 (by decide +kernel)"]
    last = len(counts) - 1
    forged = [
        f"theorem braces : reaches file {counts[0]} boundary0.state "
        "{ boundary1 with scope := { boundary1.scope with braces := 1 } } = true := by decide +kernel",
        f"theorem line : reaches file {counts[0]} boundary0.state "
        "{ boundary1 with cursor := { boundary1.cursor with line := boundary1.cursor.line + 1 } } = true := "
        "by decide +kernel",
        f"theorem extra : reaches file {counts[0] + 1} boundary0.state boundary1 = true := by decide +kernel",
        f"theorem skipped : reaches file {counts[0]} boundary0.state boundary2 = true := by decide +kernel",
        f"theorem early : finishes file {counts[last] - 1} boundary{last}.state = true := by decide +kernel",
    ]
    first = len(lines) + 1
    diagnostics = reject_lean_control(work, args, "ScanSegments.lean", "\n".join([*lines, *forged, ""]),
                                      "forged scan boundary, step count and end",
                                      *(f"ScanSegments.lean:{first + i}:" for i in range(len(forged))))
    require(diagnostics.count(": error:") == len(forged), "a scan segment control failed")


def check_manifest_source_controls(work, args, check, source, program, retained):
    # Cross the proof-module boundary and use the public reader's BOM, CRLF and inline-table paths.
    # Multibyte comment lines exercise the byte-offset lookup beyond the inline text threshold.
    comment = "#" + "λ界a" * 22 + "\r\n"
    manifest = ("\ufeff# indexed resource\r\n" + "\r\n" * 64 + comment * 15 +
                'package = { root="main.vast", edition="2026", version="0.1.0", name="boxed_pairs" }')
    args.manifest_path.write_bytes(manifest.encode())
    source.write_bytes(b"mod companion;\n" + program)
    companion = work / "companion.vast"
    companion.write_text("// sibling module\n")
    baseline, _ = check("manifest-inline", "official")
    directory = work / "manifest-inline"
    candidate = directory / "sealed.ndjson"
    peer, _ = check("manifest-inline-fast", "fast", candidate=candidate)
    require((directory / "Manifest1Steps64.lean").is_file() and any(directory.glob("Manifest1Text*.lean")) and
            baseline["physical_inputs"] == 3 and
            baseline["integer_result"] == "42" and baseline["certificate"] == peer["certificate"] and
            (directory / "preview.ll").read_bytes() == retained,
            "the batched public manifest proof must bind the selected result and complete module")
    # Replay the same BOM and comment. Only the forged end position changes.
    first_line = manifest.splitlines(keepends=True)[0]
    prefix = verify.official.lean_string(first_line)
    code = ("import VastitasOracle.ManifestCursor\nopen VastitasKernel.ManifestMetadata\n"
            "set_option maxRecDepth 65536\n"
            f"def firstLine : String := {prefix}\n"
            "example : Cursor.step firstLine {} ⟨3⟩ = "
            f"some (.yield {{}}, ⟨{len(first_line.encode())}⟩) := by with_unfolding_all rfl\n"
            "example : Cursor.step firstLine {} ⟨3⟩ = some (.yield {}, ⟨3⟩) := by with_unfolding_all rfl\n")
    reject_lean_control(work, args, "SkippedManifestComment.lean", code,
                        "unchanged manifest position", "SkippedManifestComment.lean:6:", "rfl")
    ranges = """import VastitasOracle.ManifestCursor
open VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor
def left : Piece 4 := Piece.literal "λab" ['λ', 'a', 'b'] rfl rfl
def right : Piece 4 := Piece.literal "界c" ['界', 'c'] rfl rfl
def input := (left.append right).reader
example : input.skip (· != 'c') ⟨2⟩ = ⟨7⟩ := rfl
example : input.skip (· != 'λ') ⟨0⟩ = ⟨0⟩ := rfl
example : input.extract ⟨2⟩ ⟨7⟩ = "ab界" := rfl
example : input.extract ⟨4⟩ ⟨8⟩ = "界c" := rfl
example : input.extract ⟨7⟩ ⟨2⟩ = "" := rfl
example : input.extract ⟨1⟩ ⟨3⟩ = "" := rfl
example : input.extract ⟨2⟩ ⟨5⟩ = (Reader.ofString "λab界c").extract ⟨2⟩ ⟨5⟩ := rfl
example : input.skip (fun _ => true) ⟨1⟩ = ⟨8⟩ := rfl
def incomplete := left.withAlphabet ['a', 'b'] (by decide)
"""
    diagnostics = reject_lean_control(work, args, "ManifestRanges.lean", ranges, "incomplete manifest alphabet",
                                      "ManifestRanges.lean:14:", "decide")
    require(diagnostics.count(": error:") == 1, "a manifest range or UTF-8 boundary control failed")
    # A scanned text's slot tree reader agrees with the public reader, and Lean rejects
    # a leaf numeral or byte extent that does not encode its characters and a wrong split.
    slots = """import VastitasOracle.ManifestCursor
open VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor
def left : List Char := ['λ', 'a']
def right : List Char := ['b', '界', 'c']
def chars : List Char := left ++ right
theorem spelling : "λab界c" = String.ofList chars := by with_unfolding_all rfl
def tree0 : SlotTree := .leaf 0x18800000003bc 3
theorem holds0 : tree0.Spells left := .check (by decide +kernel)
def tree1 : SlotTree := .leaf 0x64000000000000ea9a00063 5
theorem holds1 : tree1.Spells right := .check (by decide +kernel)
def tree2 : SlotTree := .node tree0 3 tree1 8
theorem holds2 : tree2.Spells (left ++ right) := .node holds0 holds1 rfl rfl
def input := treeReader chars (.leaf tree2.numeral 8)
theorem reader : Reader.ofString "λab界c" = input := treeReader_eq _ spelling holds2.collapse
example : tree2.numeral = 0x32000000000000754d0003180018800000003bc := rfl
example : tree2.peek 4 = some '界' := rfl
example : tree2.peek 5 = none := rfl
example : input.peek ⟨1⟩ = none := rfl
example : input.peek ⟨4⟩ = some '界' := rfl
example : input.next ⟨4⟩ = ⟨7⟩ := rfl
example : input.skip (· != 'c') ⟨2⟩ = ⟨7⟩ := rfl
example : input.skip (fun _ => true) ⟨1⟩ = ⟨8⟩ := rfl
example : input.extract ⟨2⟩ ⟨7⟩ = "ab界" := rfl
example : input.extract ⟨4⟩ ⟨8⟩ = "界c" := rfl
example : input.extract ⟨7⟩ ⟨2⟩ = "" := rfl
example : input.extract ⟨1⟩ ⟨3⟩ = "" := rfl
example : input.extract ⟨2⟩ ⟨5⟩ = (Reader.ofString "λab界c").extract ⟨2⟩ ⟨5⟩ := rfl
theorem forged : (SlotTree.leaf 0x64000000000000ea9a00064 5).Spells right := .check (by decide +kernel)
theorem wide : (SlotTree.leaf 0x64000000000000ea9a00063 6).Spells right := .check (by decide +kernel)
theorem shifted : (SlotTree.node tree0 2 tree1 8).Spells (left ++ right) := .node holds0 holds1 rfl rfl
"""
    diagnostics = reject_lean_control(work, args, "SlotTree.lean", slots, "forged slot numeral, extent and split",
                                      "SlotTree.lean:28:", "SlotTree.lean:29:", "SlotTree.lean:30:", "decide")
    require(diagnostics.count(": error:") == 3, "a slot tree reader control failed")
    args.manifest_path.write_bytes(manifest.replace("# indexed", "# INDEXED").encode())
    stale, _ = check("changed-manifest-comment", "fast", candidate=candidate, rejection="declaration environment differs")
    require(stale["revision_sha256"] != baseline["revision_sha256"] and stale["llvm_sha256"] == baseline["llvm_sha256"],
            "the physical manifest edit must preserve the emitted LLVM and invalidate the revision")
    companion.write_text("// indexed\n")
    check("package-source-trigger", "fast")
    require(len(list((work / "package-source-trigger").glob("Scan*.lean"))) == 1,
            "the kernel must scan the package module with a trigger")


def check_file_scale(work, args, check, counts, library_bytes, entry_bytes, aggregate_bytes, packaged):
    """Vary one physical input dimension and replay each export in both kernels."""
    source = args.source
    if packaged:
        args.source = None
        args.manifest_path = work / "Vastitas.toml"
        program = (verify.ROOT / "llvm/fixtures/ComparisonMethod.vast").read_bytes()
        retained = (verify.ROOT / "llvm/src/assembled-comparison.ll").read_bytes()
        if args.require_source_program:
            check_manifest_source_controls(work, args, check, source, program, retained)
        args.manifest_path.write_text('[package]\nname="boxed_pairs"\nversion="0.1.0"\nedition="2026"\nroot="main.vast"\n')
    else:
        program = source.read_bytes()
        retained = (verify.ROOT / "llvm/src/boxed-program.ll").read_bytes()
    for size in counts or library_bytes or entry_bytes or aggregate_bytes:
        if entry_bytes:
            metric, count = ("package-entry-bytes", 2) if packaged else ("entry-bytes", 1)
            write_padded_source(source, program, size)
        elif aggregate_bytes:
            metric = "distinct-aggregate-bytes" if args.distinct_aggregate_comments else "aggregate-bytes"
            count = 4
            per_file, extra = divmod(size, count)
            args.lib = [work / f"lib{i}.vast" for i in range(1, count)]
            for index, path in enumerate([source, *args.lib]):
                prefix = program if index == 0 else f"// library {index}\n".encode()
                seed = 1226 + index if args.distinct_aggregate_comments else None
                write_padded_source(path, prefix, per_file + (index < extra), seed=seed)
        elif library_bytes:
            metric, count = "bytes", 2
            library = work / "library.vast"
            # Fixed seed, distinct chunks, one to four UTF-8 bytes per scalar.
            prefix = "//λ界🪐".encode()
            body = random.Random(1226).randbytes((size + 1) // 2).hex().encode()
            library.write_bytes(prefix + body[:size - len(prefix) - 1] + b"\n")
            require(library.stat().st_size == size, "qualification library byte count differs")
            args.lib = [library]
        else:
            metric, count = "files", size
        while counts and len(args.lib) + 1 < count:
            path = work / f"library{len(args.lib):04}.vast"
            path.write_text("// library with no declarations\n")
            args.lib.append(path)
        result = check_file_sample(work, check, metric, size, count, retained)
        if packaged:
            require(result == "42", "expected the selected comparison method")
        if counts and count == verify.MAX_PHYSICAL_INPUTS:
            extra = work / "extra.vast"
            extra.touch()
            cmd = [args.frontend, "check", source.name, "--llvm-proof-input",
                   "--target-triple", args.target_triple, "--data-layout", args.data_layout]
            for path in [*args.lib, extra]:
                cmd.extend(["--lib", path.name])
            over = subprocess.run(cmd, cwd=work, capture_output=True, timeout=args.timeout)
            reason = f"E_LIMIT: compilation inputs exceed {verify.MAX_PHYSICAL_INPUTS} files".encode()
            require(over.returncode != 0 and not over.stdout and reason in over.stderr,
                    "one extra physical file must fail before proof publication")
        if entry_bytes and size == 16 * 1024**2:
            cmd = [args.frontend, "check", *(["--manifest-path", args.manifest_path.name] if packaged else [source.name])]
            receipt = subprocess.run([*cmd, "--print-function-revision"], cwd=work,
                                     capture_output=True, timeout=args.timeout)
            require(receipt.returncode != 0 and not receipt.stdout and b"16 MiB receipt limit" in receipt.stderr,
                    "the standalone receipt must retain its size limit")
            reject_oversized_file(work, source, cmd, args)
            print("standalone receipt and source size limits enforced", flush=True)
        if aggregate_bytes and size == 64 * 1024**2:
            extra = work / "extra.vast"
            extra.write_bytes(b"\n")
            cmd = [args.frontend, "check", source.name, "--llvm-proof-input",
                   "--target-triple", args.target_triple, "--data-layout", args.data_layout]
            for path in [*args.lib, extra]:
                cmd.extend(["--lib", path.name])
            receipt = [args.frontend, "check", source.name, "--print-function-revision"]
            for path in args.lib:
                receipt.extend(["--lib", path.name])
            standalone = subprocess.run(receipt, cwd=work, capture_output=True, timeout=args.timeout)
            require(standalone.returncode != 0 and not standalone.stdout and b"64 MiB output limit" in standalone.stderr,
                    "serializing the standalone kernel revision must still enforce the full-envelope limit")
            over = subprocess.run(cmd, cwd=work, capture_output=True, timeout=args.timeout)
            require(over.returncode != 0 and not over.stdout and b"E_LIMIT" in over.stderr,
                    "one extra byte in a fifth file must fail before publication")
            print("aggregate byte limit enforced", flush=True)


def check_external_inputs(work, frontend):
    """Exercise disk resolution without starting a proof worker."""
    root = (work / "module-paths").resolve()
    base = root / "src"
    nested = base / "space/child"
    nested.mkdir(parents=True)
    manifest = root / "Vastitas.toml"
    manifest.write_text('[package]\nname="module_paths"\nversion="0.1.0"\nedition="2026"\nroot="src/main.vast"\n')
    (base / "main.vast").write_text("mod space { pub mod child; } mod other; mod alias; "
                                    "fn main() -> Int { space::child::leaf::answer() }")
    (nested / "mod.vast").write_text("pub mod leaf;")
    body = "pub fn answer() -> Int { 42 }\n//" + "λ界🪐" * 5500 + "a"
    leaf = nested / "leaf.vast"
    leaf.write_text(body)
    (base / "other.vast").write_text(body)
    (base / "alias.vast").symlink_to(leaf)
    output = subprocess.check_output([frontend, "check", "--manifest-path", manifest, "--print-function-revision"])
    wire = json.loads(output)["input"]
    files = verify.read_sources(wire, manifest, None).files
    # Each row names the package label and the file's canonical path in the package (#1046).
    label = "module_paths@0.1.0/"
    require([p.decode() for p, _, _ in files] ==
            [label + path for path in ["Vastitas.toml", "src/main.vast", "src/space/child/mod.vast",
                                       "src/space/child/leaf.vast", "src/other.vast", "src/space/child/leaf.vast"]],
            "incorrect physical module visit order")

    def rejected(candidate, message):
        try:
            verify.read_sources(candidate, manifest, None)
        except ValueError as error:
            require(message in str(error), str(error))
        else:
            raise ValueError("accepted incorrect physical module inputs")

    leaf.write_text(body[:-1] + "b")
    rejected(wire, "source bytes changed")
    leaf.write_text(body)
    changed = deepcopy(wire)
    rows = changed["root_source"]["files"]
    rows[3]["path"], rows[4]["path"] = rows[4]["path"], rows[3]["path"]
    rejected(changed, "module path differs")
    (base / "unused.vast").write_text(body)
    changed = deepcopy(wire)
    changed["root_source"]["files"][3]["path"] = label + "src/unused.vast"
    rejected(changed, "module path differs")
    changed = deepcopy(wire)
    _, last, text = files[-1]
    changed["root_source"]["files"].append({"path": label + "src/unused.vast", "text": body,
                                            "offset": last + len(text.encode()) + 1})
    rejected(changed, "no declaring manifest or module")
    flat = base / "space/child.vast"
    flat.mkdir()
    verify.read_sources(wire, manifest, None)
    flat.rmdir()
    flat.write_text("pub mod leaf;")
    rejected(wire, "one exactly spelled source")
    flat.unlink()
    (base / "other.vast").rename(base / "OTHER.vast")
    changed = deepcopy(wire)
    changed["root_source"]["files"][4]["path"] = label + "src/OTHER.vast"
    rejected(changed, "one exactly spelled source")
    print("nested external modules, repeated source paths and file substitutions checked", flush=True)


def reject_lean_control(directory, args, filename, contents, control, *diagnostics):
    prefix = fast.pinned_lean()
    (directory / filename).write_text(contents)
    result = run_proof_worker([*verify.lean_command(prefix, args.memory), filename], cwd=directory,
                              env=verify.environment(directory, prefix), timeout=args.timeout,
                              capture_output=True, text=True)
    require(result.returncode != 0 and all(term in result.stdout for term in diagnostics),
            f"{control}: expected Lean rejection at {', '.join(diagnostics)} (exit {result.returncode})\n"
            f"{result.stdout[:1200]}{result.stderr[:400]}")
    print(f"{control} rejected by Lean", flush=True)
    return result.stdout


def check_final_library_row(directory, args):
    revision = published_revision(directory)
    captured = json.loads((directory / "capture.stdout").read_bytes())
    data = (directory / "preview.ll").read_bytes()
    names = [args.source.name, *(lib.name for lib in args.lib)]
    inputs = verify.read_sources(revision["input"], args.source, names)
    files = inputs.files.copy()
    _, offset, text = files[-1]
    files[-1] = (b"other.vast", offset, text)
    # Retain the genuine preceding batch. Change only the independently supplied
    # path in the last batch while preserving its valid wire row and byte count.
    modules = verify.authority_modules(revision, captured, args.target_triple, args.data_layout,
                                       data, inputs._replace(files=files))
    [(first, _), (last, changed)] = [(n, body) for n, body in modules if n.startswith("PhysicalBatch")]
    require((directory / (first + ".olean")).is_file() and last == "PhysicalBatch1", "expected two batches")
    reject_lean_control(directory, args, "ChangedLastBatch.lean", changed, "last-batch library path substitution", "flatLibraryStep")
    # Lambda and mu have the same UTF-8 width. The literal must spell its witness.
    reject_lean_control(directory, args, "ChangedLiteral.lean", """import PhysicalText0
open VastitasProof
example : {s : String // s.utf8ByteSize = 2} := sizedLiteral "λ" ['μ'] rfl
""", "same-width literal substitution", "rfl", "String.ofList")

    wrong = deepcopy(revision)
    wrong["input"]["root_source"]["files"][0]["path"] = "other-entry.vast"
    modules = verify.authority_modules(wrong, captured, args.target_triple, args.data_layout, data, inputs)
    entry = next(body for n, body in modules if n == first)
    reject_lean_control(directory, args, "ChangedEntryRow.lean", entry, "protected entry row path substitution", "flatEntryStep")


def check_manifest_entry_span(directory, args):
    revision = published_revision(directory)
    wire = revision["input"]
    inputs = verify.read_sources(wire, args.manifest_path.resolve(strict=True), None)
    _, offset, text = inputs.files[inputs.entry]
    owner = next(package for package in wire["packages"] if package["source"] == wire["root"])
    root_module = next(module for module in owner["modules"] if not module["path"])
    root_module["span"]["end"] = offset + len(text.encode("utf-8")) + 1
    # Keep the accepted physical files and change only the package table's span.
    # Prove the public decoder's exact error without elaborating a second,
    # deliberately stale declaration-header proof after the physical rejection.
    packages = verify.official.json_term(wire["packages"])
    filename = "ChangedPackageSpan.lean"
    (directory / filename).write_text(f"""import Authority
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof
open Lean VastitasKernel
def outsideEntry : Json := wire.setObjVal! "packages" ({packages})
example : PhysicalSources.layout outsideEntry = .error "root module is outside the physical entry" := by
  with_unfolding_all rfl
end VastitasProof
""")
    prefix = fast.pinned_lean()
    result = run_proof_worker([*verify.lean_command(prefix, args.memory), "-DwarningAsError=true", filename],
                              cwd=directory, env=verify.environment(directory, prefix), timeout=args.timeout,
                              capture_output=True, text=True)
    require(result.returncode == 0, f"wrong physical entry span rejection: {result.stdout[:1200]}{result.stderr[:400]}")
    print("root module one byte beyond the physical entry rejected by Lean", flush=True)


def check_dependency_file_contents(directory, args, manifest, module):
    revision = published_revision(directory)
    wire = revision["input"]
    inputs = verify.read_sources(wire, args.manifest_path.resolve(strict=True), None)
    rows = wire["root_source"]["files"]
    # Rows name package labels (#1046); the walk of the manifests records the
    # file on disk of each row.
    at = {location: i for i, location in enumerate(inputs.locations)}
    manifest_row, module_row = (rows[at[path.resolve()]] for path in (manifest, module))
    require(manifest_row["text"] != module_row["text"] and
            len(manifest_row["text"].encode()) == len(module_row["text"].encode()),
            "the substitution must preserve both file byte lengths")
    model = json.loads((directory / "capture.stdout").read_bytes())
    data = (directory / "preview.ll").read_bytes()
    for name, row, other in [("Manifest", manifest_row, module_row), ("Module", module_row, manifest_row)]:
        original = row["text"]
        row["text"] = other["text"]
        modules = verify.authority_modules(revision, model, args.target_triple, args.data_layout, data, inputs)
        changed = next(body for label, body in modules if label == "Authority")
        reject_lean_control(directory, args, f"ChangedDependency{name}.lean", changed,
                            f"same-length dependency {name.lower()} substitution",
                            "Tactic `rfl` failed", "is not definitionally equal")
        row["text"] = original


def check_observed_rows(directory, args):
    directory.mkdir()
    manifest = directory / "Vastitas.toml"
    manifest.write_text('[package]\nname = "observed_rows"\nversion = "0.1.0"\nedition = "2026"\nroot = "main.vast"\n')
    helpers = "".join(f"fn f{i}(x: Int) -> Int {{ x }}\n" for i in range(8))
    (directory / "main.vast").write_text(helpers + """pub fn main() -> StdIO<Int> {
    StdIO::from_fn(fn(log: &mut StdErr) -> Int !{io.stderr(log)} {
        let a = log.show_or_exit(42);
        let b = log.show_or_exit(a);
        b
    })
}
""")
    revision = subprocess.check_output([args.frontend, "check", "--manifest-path", manifest.name,
                                        "--print-function-revision"], cwd=directory, timeout=args.timeout)
    wire = json.loads(revision)["input"]
    package, = wire["packages"]
    module, = package["modules"]
    funcs = module["functions"]
    require(len(funcs) == 9 and funcs[-1]["name"] == "main", "expected the observed entry after eight functions")
    modules = list(verify.declaration_modules(wire))
    # The pure function decoder consumes the stripped body. The package must
    # retain both observations in their original statement positions.
    modules.append(("RetainedObservations", source_decode.module("import SourceOperators",
        'example : packageResult0.val.modules.map (·.observations) = '
        '[[("main", [⟨0, "42"⟩, ⟨1, "a"⟩])]] := by with_unfolding_all rfl')))
    prefix = fast.pinned_lean()
    env = verify.environment(directory, prefix)
    for name, body in modules:
        filename = name + ".lean"
        (directory / filename).write_text(body)
        result = run_proof_worker([*verify.lean_command(prefix, args.memory), "-DwarningAsError=true",
                                   "-o", name + ".olean", filename], cwd=directory, env=env,
                                  timeout=args.timeout, capture_output=True, text=True)
        require(result.returncode == 0, f"{name}: {result.stdout[:1200]}{result.stderr[:400]}")
    funcs[-1]["observations"][-1]["label"] = 42
    # The function rows are decoded in chunk modules; the last holds `main` (#1061).
    changed = [body for name, body in verify.declaration_modules(wire) if name.startswith("SourceChunk0_")][-1]
    reject_lean_control(directory, args, "ChangedObservation.lean", changed,
                        "malformed annotation on the final function", "the decoder rejects its input")


def check_physical_inputs(work, args, source, check):
    """Compile the same helper through each loader and replay a stale proof."""
    check_observed_rows(work / "observed-rows", args)
    check_external_inputs(work, args.frontend)
    # The same long source text passes through both the wire and the physical layout.
    helper = 'fn helper(x: Int) -> Int { x + x } // "λ1" 🪐 e\u0301 \\end\r\n'
    library = work / "helper.vast"
    flat_helper = helper + "// " + "quoted 🪐 e\u0301 " * 160 + "end λ1\r\n"
    library.write_text(flat_helper)
    source.write_text("fn main() -> Int { helper(21) } // " + "λ界🪐 abc" * 180 + "\n")
    # Place the edited helper just across the production proof-batch boundary.
    # Reuse the same CI checks for positive and stale flat-library revisions.
    libraries = [work / f"empty{i}.vast" for i in range(verify.ROWS_PER_MODULE - 1)]
    if sys.platform.startswith("linux"):
        libraries[0] = work / os.fsdecode(b"empty-\xff.vast")
    for empty in libraries:
        empty.write_text("// no declarations\n")
    args.lib = [*libraries, library]
    dep = work / "dep"
    metadata = '\ufeff' + DEPENDENCY_MANIFEST
    for label in ("library", "manifest"):
        if label == "library":
            changed_file, replacement, count = library, flat_helper.replace("end λ1", "end λ2"), len(args.lib) + 1
        else:
            main = "pub fn main() -> Int { dep::units::helper(21) } //" + "λ界🪐 abc" * 180 + "\n"
            manifest, dep_manifest, unit = dependency_files(work, main, "pub " + helper, metadata)
            write_padded_source(dep_manifest, (metadata + "# revision A\n").encode(), 65536, comment=b"#")
            write_padded_source(unit, ("pub " + helper).encode(), 65536)
            changed_file, count = dep_manifest, 5
            replacement = dep_manifest.read_text().replace("revision A", "revision B", 1)
            args.manifest_path, args.source, args.lib = manifest, None, []
        baseline, _ = check(label, "official", keep_authority=True)
        image = work / label / "sealed.ndjson"
        peer, _ = check(label + "-fast", "fast", candidate=image)
        require(baseline["physical_inputs"] == count and baseline["certificate"] == peer["certificate"]
                and baseline["integer_result"] == "42", f"{label} source closure differs")
        if label == "library":
            if sys.platform.startswith("linux"):
                encoded = published_revision(work / label)["input"]["root_source"]["files"][1]["path"]
                require(encoded == list(os.fsencode(libraries[0].name)), "wire differs from the raw filename")
            check_final_library_row(work / label, args)
        if label == "manifest":
            check_manifest_entry_span(work / label, args)
            check_dependency_file_contents(work / label, args, dep_manifest, unit)
            wire = published_revision(work / label)["input"]
            app = next(p for p in wire["packages"] if p["source"] == wire["root"])
            app["dependencies"].clear()
            try:
                verify.read_sources(wire, manifest.resolve(strict=True), None)
            except ValueError as error:
                require("manifest and wire dependencies differ" in str(error), str(error))
            else:
                raise ValueError("the physical manifest must reject an omitted dependency")
            print("omitted dependency rejected against the physical manifest", flush=True)
        changed_file.write_text(replacement)
        stale, _ = check(label + "-stale", "fast", candidate=image, rejection="declaration environment differs")
        require(baseline["llvm_sha256"] == stale["llvm_sha256"]
                and baseline["revision_sha256"] != stale["revision_sha256"], f"{label} stale control differs")
        image.unlink()

    dep_manifest.write_text(metadata + "# revision B")
    # A lawful field edit in a dependency can preserve every executable instruction.
    source.write_bytes((verify.ROOT / "llvm/fixtures/OrderedCalls.vast").read_bytes())
    library = dep / "main.vast"
    declarations = """pub indexed marker A;
pub indexed marker B;
pub indexed implementation X(A, affine_descriptor) capabilities();
pub indexed implementation Y(A, affine_descriptor) capabilities();
pub indexed classification C { parents(); domain(X, Y); };
pub indexed family Rel(object(C), object(C)) = token constraints(same_base(0, 1));
pub indexed family Tag(natural) = token constraints();
pub indexed package Hidden { case(Y, A) { Tag(7); } };
pub indexed primitive chosen = descriptor(Y);
"""
    fixtures = verify.ROOT / "tests/fixtures"
    groups = [
        ("indexed-definitions", declarations, [
            ("marker", "X(A,", "X(B,"),
            ("domain", "domain(X, Y)", "domain(Y, X)"),
            ("family-slot", "same_base(0, 1)", "same_base(1, 0)"),
            ("package-index", "Tag(7);", "Tag(8);"),
            ("primitive-argument", "descriptor(Y)", "descriptor(X)"),
        ]),
        ("metric-frames", (fixtures / "metric-frame-source.vast").read_text(), [
            ("metric-gram", "gram((2, 0,)", "gram((3, 0,)"),
            ("evidence-subject", "nondegenerate(Written)", "nondegenerate(Default)"),
            ("frame-inverse", "(x, 1,),) inverse = columns((1, 0,), (-x, 1,)",
                              "(y, 1,),) inverse = columns((1, 0,), (-y, 1,)"),
        ]),
        ("indexed-records", (fixtures / "indexed-record-source.vast").read_text(), [
            ("scale-magnitude", "frac(1, 2) of Period", "frac(1, 3) of Period"),
            ("module-basis", "basis(ground, excited)", "basis(excited, ground)"),
            ("manifold-witness", "by(u -> South::y);", "by(u -> South::y + 0);"),
        ]),
    ]
    retained = (verify.ROOT / "llvm/src/ordered-calls.ll").read_bytes()
    for group, declarations, edits in groups:
        library.write_text(declarations)
        baseline, _ = check(group, "official")
        compiled = work / group
        candidate = compiled / "sealed.ndjson"
        replay, _ = check(group + "-fast", "fast", candidate=candidate)
        require(baseline["physical_inputs"] == 4 and baseline["integer_result"] == "23" and
                baseline["certificate"] == replay["certificate"] and (compiled / "preview.ll").read_bytes() == retained,
                f"{group} and the ordered calls must share one certificate")
        if group == "indexed-records":
            check_last_declaration(compiled, args)
        for label, old, new in edits:
            require(declarations.count(old) == 1, "expected one " + label + " field")
            library.write_text(declarations.replace(old, new))
            stale, _ = check(group + "-stale-" + label, "fast", candidate=candidate,
                             rejection="declaration environment differs")
            require(stale["revision_sha256"] != baseline["revision_sha256"] and
                    (work / (group + "-stale-" + label) / "preview.ll").read_bytes() == retained,
                    "a stale " + label + " must change the revision and preserve the LLVM bytes")
        candidate.unlink()


def check_last_declaration(directory, args):
    wire = published_revision(directory)["input"]
    (p, m, rows), = ((i, j, mod["indexed_declarations"])
                     for i, pkg in enumerate(wire["packages"]) for j, mod in enumerate(pkg["modules"])
                     if mod.get("indexed_declarations"))
    require(len(rows) > 8, "expected more than eight declarations")
    rows[-1]["kind"] = "invalid"
    body, = (source for name, source in verify.declaration_modules(wire) if name == f"SourcePackage{p}")
    reject_lean_control(directory, args, "InvalidLastDeclaration.lean", body,
                        "malformed final indexed declaration", "the decoder rejects its input")


def check_package_substitutions(wire, manifest):
    # Keep all six physical files and the compiled module unchanged.
    root = wire["packages"][-1]
    require(len(root["dependencies"]) == 2, "expected two direct dependencies")
    for label, mutate, diagnostic in [
        ("dependency order", lambda ps: ps[-1]["dependencies"].reverse(), "manifest and wire dependencies"),
        ("dependency target", lambda ps: ps[-1]["dependencies"][0].update(target=ps[-1]["dependencies"][1]["target"]),
         "manifest and wire dependencies"),
        ("package order", lambda ps: ps.reverse(), "manifest dependency order"),
    ]:
        altered = deepcopy(wire)
        mutate(altered["packages"])
        try:
            verify.read_sources(altered, manifest, None)
        except ValueError as error:
            require(diagnostic in str(error), str(error))
        else:
            raise ValueError(f"accepted a substituted {label}")


def check_uncalled_declaration(directory, args, family):
    revision = published_revision(directory)
    pure = revision["pure"]
    # Both packages seal the same family. Only borrowed-operator calls it.
    require(family in revision["families"] and not pure["calls"] and not pure["dispatch_calls"],
            "expected the same sealed family without a call")
    methods = [s for s in pure["symbols"] if s["id"] == family["id"]]
    definitions = {s["specialization"]["definition"] for s in methods}
    require(len(pure["symbols"]) == 6 and any(s["id"]["name"] == "main" for s in pure["symbols"])
            and len(definitions) == 5, "expected main and five distinct family specializations in the revision")
    site, = pure["operator_sites"]
    method, = (s for s in methods if s["core"] == site["core"])
    row, = family["dispatch"]
    require(method["specialization"]["definition"] == row["selected"]["definition"]
            and site["id"]["name"] == "add" and site["key"] == ["Int", "Int"],
            "the uncalled contribution must still record its integer addition")
    wire = revision["input"]
    index, = (i for i, pkg in enumerate(wire["packages"]) if pkg["name"] == "edit_base")
    base = wire["packages"][index]
    method, = base["modules"][0]["methods"]
    result = method["body"]["result"]
    require(method["name"] == "choose" and result["kind"] == "integer" and result["value"] == "0",
            "expected the uncalled fallback method")
    # Only the encoded fallback changes. Keep the file texts, owner graph and LLVM bytes.
    result["kind"] = "invalid"
    mutated = next(body for name, body in verify.declaration_modules(wire) if name == f"SourcePackage{index}")
    reject_lean_control(directory, args, "InvalidFallback.lean", mutated,
                        "malformed uncalled method body", "the decoder rejects its input",
                        "unknown indexed expression kind")
    result.update(kind="integer", value="1")
    old_header = "VastitasProof.Source.headerWire"
    changed = verify.official.json_term(dict(wire, root_source=None))
    reject_lean_control(directory, args, "StaleFallback.lean", f"""import SourceOperators
open Lean VastitasKernel.ResourceSource
def changed : Json := {changed}
example : Wire.requestFields changed = Wire.requestFields {old_header} := by with_unfolding_all rfl
""", "saved decoder proof for a different uncalled literal", "rfl", "Wire.requestFields")


def check_borrowed_operator(work, args, check):
    args.source = None
    args.manifest_path = verify.ROOT / "llvm/fixtures/borrowed-operator/Vastitas.toml"
    compiled = work / "borrowed-operator"
    official, _ = check("borrowed-operator", "official")
    peer, _ = check("borrowed-operator-fast", "fast", candidate=compiled / "sealed.ndjson")
    require(official["certificate"] == peer["certificate"] and official["physical_inputs"] == 6
            and official["integer_result"] == "42", "wrong assembled package certificate")
    nanoda, = (phase for phase in peer["phases"] if phase["phase"] == "nanoda")
    peak_mib = nanoda["peak_rss_bytes"] / 2**20
    require(peak_mib <= 1536, f"borrowed-operator nanoda peak {peak_mib:.1f} MiB exceeds 1,536 MiB")
    print(f"borrowed-operator nanoda peak {peak_mib:.1f} MiB", flush=True)
    retained = verify.ROOT / "llvm/src/borrowed-operator.ll"
    require((compiled / "preview.ll").read_bytes() == retained.read_bytes(), "different assembled module")
    revision = published_revision(compiled)
    check_package_substitutions(revision["input"], args.manifest_path.resolve())
    pure = revision["pure"]
    call, = pure["dispatch_calls"]
    family, = (f for f in revision["families"] if f["id"] == call["id"])
    selected, = (row["selected"] for row in family["dispatch"] if row["key"] == call["key"])
    require(family["id"]["package"]["name"] == "edit_base" and
            selected["origin"]["contribution"]["package"]["name"] == "edit_addon" and
            (selected["ordinal"], selected["definition"]) == (call["method"], call["definition"]),
            "borrowed method differs from its family and contribution")
    site, = pure["operator_sites"]
    require(site["core"] == call["core"] and site["id"]["name"] == "add" and site["key"] == ["Int", "Int"],
            "addition recorded in a different specialization")
    bodies = json.loads((compiled / "capture.stdout").read_bytes())["functions"]
    sibling, = (s for s in pure["symbols"] if s["id"] == family["id"] and s["core"] != call["core"]
                and bodies[s["core"]]["blocks"][0]["params"] == ["Int", "Int"])
    call.update(core=sibling["core"], definition=sibling["specialization"]["definition"])
    wrong = work / "other-method.json"
    wrong.write_text(json.dumps(revision))
    result = subprocess.run([args.frontend, "check", "--manifest-path", args.manifest_path, "--llvm-preview",
                             "--target-triple", args.target_triple, "--data-layout", args.data_layout,
                             "--expect-function-revision", wrong], capture_output=True, timeout=args.timeout)
    require(result.returncode != 0 and not result.stdout and b"E_FUNCTION_REVISION" in result.stderr,
            "a same-signature sibling must fail before any module bytes are published")
    print("same-family (Int, Int) sibling rejected by the public emitter", flush=True)
    (compiled / "sealed.ndjson").unlink()

    args.manifest_path = verify.ROOT / "llvm/fixtures/uncalled-operator/Vastitas.toml"
    uncalled, _ = check("uncalled-operator", "official", keep_authority=True)
    compiled = work / "uncalled-operator"
    peer, _ = check("uncalled-operator-fast", "fast", candidate=compiled / "sealed.ndjson")
    require(uncalled["certificate"] == peer["certificate"] and uncalled["functions"] == 1
            and uncalled["physical_inputs"] == 6 and uncalled["integer_result"] == "7",
            "only the entry returning 7 should reach the uncalled-operator module")
    retained = verify.ROOT / "llvm/src/uncalled-operator.ll"
    require((compiled / "preview.ll").read_bytes() == retained.read_bytes(), "different uncalled-family module")
    check_uncalled_declaration(compiled, args, family)



if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    suites = ["boxed", "inputs", "assembly"]
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--file-counts", type=int, nargs="+", metavar="N",
                           help=f"qualify increasing physical input counts (1 to {verify.MAX_PHYSICAL_INPUTS}) in both modes")
    selection.add_argument("--declaration-counts", type=int, nargs="+", metavar="N",
                           help="replay increasing counts of physical marker declarations in one dependency module")
    selection.add_argument("--library-bytes", type=int, nargs="+", metavar="N",
                           help="qualify increasing UTF-8 byte sizes of one flat library in both modes")
    selection.add_argument("--entry-bytes", type=int, nargs="+", metavar="N",
                           help="qualify increasing sizes of a single entry with a repeated UTF-8 comment")
    selection.add_argument("--source-program-bytes", type=int, nargs="+", metavar="N",
                           help="prove full public wire decoding and the boxed stage on these flat entry sizes")
    selection.add_argument("--aggregate-bytes", type=int, nargs="+", metavar="N",
                           help="qualify the total bytes of four flat files with repeated UTF-8 comments")
    selection.add_argument("--package-entry-bytes", type=int, nargs="+", metavar="N",
                           help="qualify the assembled comparison package at increasing entry sizes")
    selection.add_argument("--manifest-bytes", type=int, nargs="+", metavar="N",
                           help="check the public source decoder and LLVM in both modes at increasing manifest sizes")
    selection.add_argument("--dependency-file-bytes", type=int, nargs="+", metavar="N",
                           help="qualify a dependency manifest and its external module at each file size")
    selection.add_argument("--package-depths", type=int, nargs="+", metavar="N",
                           help="qualify dependency chains ending in a shared leaf at increasing depths")
    selection.add_argument("--package-widths", type=int, nargs="+", metavar="N",
                           help="check the public decoder with N distinct direct dependencies in both modes")
    selection.add_argument("--suite", choices=[*suites, "host", "finite", "storage", "entry", "library"],
                           help="run one suite (default: all full suites)")
    parser.add_argument("--with-entry-comment", action="store_true",
                        help="append the 64 KiB comment payload to the entry in a file-count sweep")
    parser.add_argument("--distinct-aggregate-comments", action="store_true",
                        help="fill the aggregate byte sweep with deterministic nonrepeating ASCII comment chunks")
    parser.add_argument("--frontend", type=Path, default=verify.ROOT / "target/lake/release/vastitas-check")
    parser.add_argument("--timeout", type=int, default=120, metavar="SECONDS", help="wall time limit per worker")
    verify.add_memory_argument(parser)
    parser.add_argument("--require-source-program", action="store_true",
                        help="also check the public decoder for each physical file and package in a file or dependency scale run")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("positive timeout required")
    if args.require_source_program and not (args.file_counts or args.library_bytes or args.entry_bytes
                                            or args.source_program_bytes or args.aggregate_bytes or args.package_entry_bytes
                                            or args.dependency_file_bytes or args.package_depths or args.package_widths or args.manifest_bytes):
        parser.error("--require-source-program requires a file, byte or package depth scale")
    if args.with_entry_comment and not args.file_counts:
        parser.error("--with-entry-comment requires --file-counts")
    if args.distinct_aggregate_comments and not args.aggregate_bytes:
        parser.error("--distinct-aggregate-comments requires --aggregate-bytes")
    if args.file_counts and (args.file_counts != sorted(set(args.file_counts)) or
                             args.file_counts[0] < 1 or args.file_counts[-1] > verify.MAX_PHYSICAL_INPUTS):
        parser.error(f"--file-counts must increase strictly within 1 to {verify.MAX_PHYSICAL_INPUTS}")
    if args.library_bytes and (args.library_bytes != sorted(set(args.library_bytes)) or
                               args.library_bytes[0] < 16 or args.library_bytes[-1] > 16 * 1024**2):
        parser.error("--library-bytes must increase strictly between 16 bytes and 16 MiB")
    entry_bytes = args.entry_bytes or args.package_entry_bytes or args.source_program_bytes
    if entry_bytes:
        fixture = "ComparisonMethod" if args.package_entry_bytes else "BoxedProgram"
        minimum = (verify.ROOT / f"llvm/fixtures/{fixture}.vast").stat().st_size + 3
        if (entry_bytes != sorted(set(entry_bytes)) or
                entry_bytes[0] < minimum or entry_bytes[-1] > 16 * 1024**2):
            parser.error(f"entry sizes must increase strictly between {minimum} bytes and 16 MiB")
    if args.aggregate_bytes:
        minimum = 4 * ((verify.ROOT / "llvm/fixtures/BoxedProgram.vast").stat().st_size + 3)
        if (args.aggregate_bytes != sorted(set(args.aggregate_bytes)) or
                args.aggregate_bytes[0] < minimum or args.aggregate_bytes[-1] > 64 * 1024**2):
            parser.error(f"aggregate sizes must increase strictly between {minimum} bytes and 64 MiB")
    if args.manifest_bytes:
        minimum = len(MANIFEST_HEADER) + len(MANIFEST_FIELDS) + 2
        if (args.manifest_bytes != sorted(set(args.manifest_bytes)) or
                args.manifest_bytes[0] < minimum or args.manifest_bytes[-1] > 16 * 1024**2):
            parser.error(f"manifest sizes must increase strictly between {minimum} bytes and 16 MiB")
    if args.dependency_file_bytes:
        minimum = max(len(DEPENDENCY_MANIFEST.encode()) + 2, len(DEPENDENCY_UNIT.encode()) + 3)
        if (args.dependency_file_bytes != sorted(set(args.dependency_file_bytes)) or
                args.dependency_file_bytes[0] < minimum or args.dependency_file_bytes[-1] > 16 * 1024**2):
            parser.error(f"--dependency-file-bytes must increase strictly between {minimum} bytes and 16 MiB")
    if args.declaration_counts and (args.declaration_counts != sorted(set(args.declaration_counts))
                                    or args.declaration_counts[0] < 1):
        parser.error("--declaration-counts requires strictly increasing positive counts")
    if args.package_widths:
        maximum = verify.MAX_PHYSICAL_INPUTS // 2 - 1
        if (args.package_widths != sorted(set(args.package_widths)) or args.package_widths[0] < 1 or
                args.package_widths[-1] > maximum):
            parser.error(f"package widths must increase strictly between 1 and {maximum} direct dependencies")
    if args.package_depths and (args.package_depths != sorted(set(args.package_depths)) or
                                args.package_depths[0] < 2 or args.package_depths[-1] > PACKAGE_NESTING):
        parser.error(f"--package-depths must increase strictly between 2 and {PACKAGE_NESTING}")
    scale = (args.file_counts or args.declaration_counts or args.library_bytes or entry_bytes or
             args.aggregate_bytes or args.dependency_file_bytes or args.package_depths or args.package_widths or args.manifest_bytes)
    selected = [args.suite or "file-scale"] if args.suite or scale else suites
    for suite in selected:
        with tempfile.TemporaryDirectory(prefix=f"vastitas-{suite}-regression-") as tmp:
            run(Path(tmp), suite, args.frontend.resolve(), args.memory, file_counts=args.file_counts,
                declaration_counts=args.declaration_counts, library_bytes=args.library_bytes,
                entry_bytes=entry_bytes, aggregate_bytes=args.aggregate_bytes, manifest_bytes=args.manifest_bytes,
                dependency_bytes=args.dependency_file_bytes, packaged=bool(args.package_entry_bytes),
                package_depths=args.package_depths, package_widths=args.package_widths, with_entry_comment=args.with_entry_comment,
                distinct_aggregate_comments=args.distinct_aggregate_comments,
                require_source_program=bool(args.source_program_bytes or args.manifest_bytes or args.package_widths or args.require_source_program),
                timeout=args.timeout)
