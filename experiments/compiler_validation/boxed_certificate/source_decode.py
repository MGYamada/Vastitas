"""Generate the protocol-10 declaration decoder's proofs, checked by kernel evaluation."""
from fast_check import official, require


# The existing assembly fixtures have up to three packages and replay directly.
INLINE_PACKAGES = 3
ORACLE = "import VastitasOracle.CertificatePackages"
PACKAGES = "VastitasOracle.CertificatePackages"
# The kernel decodes consecutive function rows of at most this many bytes of
# Lean text in one declaration and module (#1061); a longer row is decoded alone.
FUNCTION_CHUNK_BYTES = 49152
# The kernel decodes the other declarations of a module as one row. Its
# compiled literal takes memory that grows with this text.
DECLARATION_ROW_BYTES = 524288


def json_object(fields, replacements, quote=official.lean_string):
    pairs = [(official.lean_string(key), replacements[key] if key in replacements else official.json_term(fields[key], quote))
             for key in sorted(fields)]
    return "(Json.mkObj [" + ", ".join(f"({key}, {value})" for key, value in pairs) + "])"


def module(imports, body):
    return f"""{imports}
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace VastitasProof.Source
open Lean VastitasKernel VastitasKernel.ResourceSource
{body}
end VastitasProof.Source
"""


def empty_package_witness(package):
    """Return a typed value and its decoder equation for packages containing only module envelopes."""
    if "geometry_compat" in package:
        return None
    modules = []
    equation = "by with_unfolding_all rfl"
    for m in package["modules"]:
        if any(value != [] for key, value in m.items() if key not in {"path", "public", "span"}):
            return None
        positions = [m["span"][key] for key in ("start", "end", "line", "column")]
        if type(m["public"]) is not bool or any(type(n) is not int or n < 0 for n in positions):
            return None
        span = "⟨" + ", ".join(map(str, positions)) + "⟩"
        if (len(package["modules"]) == 1 and m["public"] and m["path"] == []
                and set(m) == {"functions", "generics", "imports", "methods", "path", "public", "span"}):
            location = official.json_term(m["span"])
            equation = (f"VastitasOracle.CertificateEmptyModule.package (location := {location}) "
                        f"(position := {span}) (by with_unfolding_all rfl) (by with_unfolding_all rfl) "
                        "(by with_unfolding_all rfl)")
        path = ", ".join(map(official.lean_string, m["path"]))
        envelope = (f"{{path := [{path}], isPublic := {str(m['public']).lower()}, span := {span}, "
                    "imports := [], functions := [], generics := [], methods := []}")
        modules.append(f"{{pureModule := {{module := {envelope}, declarations := []}}, functions := []}}")
    identity = ", ".join(official.lean_string(package[k]) for k in ("source", "name", "version"))
    deps = ", ".join(f"⟨{official.lean_string(d['alias'])}, {official.lean_string(d['target'])}⟩"
                     for d in package["dependencies"])
    return f"{{id := ⟨{identity}⟩, dependencies := [{deps}], modules := [{', '.join(modules)}]}}", equation


def nested(items, join):
    """Right-nest `items` with the binary term `join`, such as `a ++ (b ++ c)`."""
    term = items[-1]
    for item in reversed(items[:-1]):
        term = join(item, term)
    return term


def splittable(package):
    """Whether each module of the package has an array of function rows to split.
    A malformed package is decoded whole, so that the kernel rejects it."""
    modules = package.get("modules") if type(package) is dict else None
    return type(modules) is list and all(
        type(m) is dict and type(m.get("functions")) is list for m in modules)


def function_chunks(index, package):
    """Split each module's function rows into chunk modules of bounded text.

    Returns the chunk modules and, per module, the row and chunk names that the
    package module uses."""
    chunks, modules = [], []
    for m, module_row in enumerate(package["modules"]):
        names, pending, pending_bytes, own = [], [], 0, []
        unobserved = all(type(f) is dict and "observations" not in f for f in module_row["functions"])

        def flush():
            nonlocal pending, pending_bytes
            if pending:
                c = len(chunks)
                rows = ", ".join(row for row, _ in pending)
                body = [text for _, text in pending]
                body.append(f"def fnChunk{index}_{c} : {{fs : List Indexed.FunctionSource.Function // "
                            f"[{rows}].mapM Indexed.Wire.function = .ok fs}} :=\n"
                            f"  kernel_decode% ([{rows}].mapM Indexed.Wire.function)")
                if unobserved and len(pending) < len(module_row["functions"]):
                    body.append(f"theorem fnChunk{index}_{c}Plain : {PACKAGES}.Unobserved [{rows}] := by\n  "
                                f"unfold {PACKAGES}.Unobserved\n  exact kernel_rfl%")
                chunks.append((f"SourceChunk{index}_{c}", module(ORACLE, "\n".join(body))))
                own.append((f"fnChunk{index}_{c}", [row for row, _ in pending]))
                pending, pending_bytes = [], 0

        for k, function in enumerate(module_row["functions"]):
            row = f"fnRow{index}_{m}_{k}"
            text = f"def {row} : Json := {official.json_term(function)}"
            names.append(row)
            if type(function) is dict and "observations" in function:
                # The pure decoder reads the row without its observations.
                bare = f"fnBare{index}_{m}_{k}"
                text += (f"\ndef {bare} : Json := "
                         f"((Wire.observedFunction {row}).map Prod.fst).toOption.getD .null")
                row = bare
            size = len(text.encode())
            if pending and pending_bytes + size > FUNCTION_CHUNK_BYTES:
                flush()
            pending.append((row, text))
            pending_bytes += size
        flush()
        modules.append((names, own, unobserved))
    return chunks, modules


def module_definitions(index, package, modules):
    """Each module's row and its decoder equation from the decoded chunks."""
    body = []
    for m, (module_row, (names, own, unobserved)) in enumerate(zip(package["modules"], modules)):
        row = f"moduleRow{index}_{m}"
        size = len(json_object(module_row, {"functions": ".arr #[]"}).encode())
        require(size <= DECLARATION_ROW_BYTES, f"the declarations of one module exceed {DECLARATION_ROW_BYTES} bytes")
        functions = ".arr #[" + ", ".join(names) + "]"
        body.append(f"def {row} : Json := {json_object(module_row, {'functions': functions})}")
        if own:
            rows = nested(["[" + ", ".join(chunk_rows) + "]" for _, chunk_rows in own],
                          lambda a, b: f"{a} ++ ({b})")
            values = nested([f"{chunk}.val" for chunk, _ in own], lambda a, b: f"{a} ++ ({b})")
            decoded = nested([f"{chunk}.property" for chunk, _ in own],
                             lambda a, b: f"({PACKAGES}.append_rows {a} {b})")
        else:
            rows, values, decoded = "[]", "[]", "(by rfl)"
        result = f"moduleResult{index}_{m}"
        if unobserved and len(own) > 1:
            plain = nested([f"{chunk}Plain" for chunk, _ in own],
                           lambda a, b: f"({PACKAGES}.unobserved_append {a} {b})")
            rest = f"{PACKAGES}.residual {row}"
            assemble = f"{PACKAGES}.module_unobserved (rows := {rows}) kernel_rfl% {plain} kernel_rfl% kernel_rfl%"
        else:
            rest = f"Wire.moduleWith (fun _ => .ok []) {row}"
            assemble = f"{PACKAGES}.module_of_rows (rows := {rows}) kernel_rfl%"
        body.append(f"def {result} : {{m : ResourceSource.Module // {rest} = .ok m}} :=\n  kernel_decode% ({rest})")
        body.append(f"theorem moduleDecoded{index}_{m} : Wire.module {row} = .ok ({PACKAGES}.fillFunctions {result}.val ({values})) :=\n"
                    f"  {assemble}\n"
                    f"    {decoded} {result}.property")
    return body


def package_modules(index, package, *, manifest_identities=False):
    """Decode the package by kernel evaluation, with its function rows in
    chunk modules. Returns the chunk modules and then the package module."""
    name, row, result = f"SourcePackage{index}", f"packageRow{index}", f"packageResult{index}"
    # A package of module envelopes alone has no rows to decode.
    empty = empty_package_witness(package) if manifest_identities else None
    chunks = []
    if empty is not None:
        value, equation = empty
        definitions = [f"def {row} : Json := {official.json_term(package)}"]
        decoded = (f"def packageValue{index} : Package := {value}\n"
                   f"def {result} : {{p : Package // Wire.package {row} = .ok p}} := "
                   f"⟨packageValue{index}, {equation}⟩")
    elif not splittable(package):
        definitions = [f"def {row} : Json := {official.json_term(package)}"]
        decoded = (f"def {result} : {{p : Package // Wire.package {row} = .ok p}} :=\n"
                   f"  kernel_decode% (Wire.package {row})")
        if manifest_identities:
            decoded += f"\nabbrev packageValue{index} := {result}.val"
    else:
        chunks, modules = function_chunks(index, package)
        definitions = module_definitions(index, package, modules)
        module_rows = ", ".join(f"moduleRow{index}_{m}" for m in range(len(modules)))
        definitions.append(f"def {row} : Json := {json_object(package, {'modules': f'.arr #[{module_rows}]'})}")
        header = f"packageHeader{index}"
        definitions.append(f"def {header} : {{h : Indexed.Wire.PackageMetadata // "
                           f"Indexed.Wire.packageMetadata {row} = .ok h}} :=\n"
                           f"  kernel_decode% (Indexed.Wire.packageMetadata {row})")
        mapped = "".join(f"({PACKAGES}.map_row moduleDecoded{index}_{m} " for m in range(len(modules)))
        mapped += "(by rfl)" + ")" * len(modules)
        decoded = (f"def {result} : {{p : Package // Wire.package {row} = .ok p}} :=\n"
                   f"  ⟨_, {PACKAGES}.package_of_modules (rows := [{module_rows}]) kernel_rfl%\n"
                   f"    {mapped} {header}.property⟩")
        if manifest_identities:
            decoded += f"\nabbrev packageValue{index} := {result}.val"
    body = [*definitions, decoded]
    if manifest_identities:
        def source_identity(path):
            # A label name@version/Vastitas.toml holds no ':', so evaluation
            # decides that it is not reserved (#1046).
            return "(by cbv)"

        deps = package["dependencies"]
        targets = "".join(f"(dependencyIdentity {source_identity(d['target'])} " for d in deps)
        body.append(f"open VastitasOracle.CertificatePackages in\n"
                    f"theorem identity{index} : usesReservedIdentity packageValue{index} = false :=\n"
                    f"  ownerIdentity _ {source_identity(package['source'])} {targets}rfl{')' * len(deps)}")
    imports = "\n".join([ORACLE, *(f"import {chunk}" for chunk, _ in chunks)])
    return [*chunks, (name, module(imports, "\n".join(body)))]


def declaration_modules(wire):
    """Decode each package once and check the identities and operators on the recovered program."""
    imports, rows, values, steps = [], [], [], []
    manifest_identities = len(wire["packages"]) > INLINE_PACKAGES
    for i, package in enumerate(wire["packages"]):
        yield from package_modules(i, package, manifest_identities=manifest_identities)
        imports.append(f"import SourcePackage{i}")
        rows.append(f"packageRow{i}")
        values.append(f"packageValue{i}" if manifest_identities else f"packageResult{i}.val")
        steps.append(f"VastitasOracle.CertificatePackages.map_row packageResult{i}.property (")
    package_rows = ", ".join(rows)
    projected = {key: None if key in {"root_source", "expected_function_revision"} else value
                 for key, value in wire.items()}
    header = json_object(projected, {"packages": f".arr #[{package_rows}]"})
    root, file = map(official.lean_string, (wire["root"], wire["file"]))
    legacy = "true" if wire.get("legacy_geometry") is True else "false"
    mapped = "".join(steps) + "by rfl" + ")" * len(steps)
    yield "SourceFields", module("\n".join([ORACLE, *imports]), f"""def headerWire : Json := {header}
def raw : Program := {{file := {file}, root := {root}, legacyGeometry := {legacy}, packages := [{', '.join(values)}]}}
theorem fields : Wire.decodeFields headerWire = .ok raw :=
  VastitasOracle.CertificatePackages.fields_of_packages (rows := [{package_rows}])
    (by with_unfolding_all rfl) ({mapped})""")
    ids = "cbv"
    if manifest_identities:
        per_package = ", ".join(f"identity{i}" for i in range(len(values)))
        ids = ("\n  apply VastitasOracle.CertificatePackages.manifestIdentities\n"
               "  · change VastitasKernel.reservedSource " + root + " = false; cbv\n"
               "  · change List.any [" + ", ".join(values) + "] _ = false\n"
               f"    simp only [List.any_cons, List.any_nil, Bool.false_or, {per_package}]")
    elif wire["root"] == "vastitas:compat:flat":
        ids = f"exact {PACKAGES}.flat_identities (by rfl)"
    yield "SourceIdentities", module("import SourceFields",
        f"theorem identities : (Wire.reservedIdentities raw.root raw.packages).isOk = true := by {ids}")
    yield "SourceOperators", module("import SourceIdentities", """theorem operators : (Wire.operatorNames raw).isOk = true := by
  first
  | exact VastitasOracle.CertificateOperators.plain_operators (by rfl)
  | cbv
theorem decoded : (Wire.sourceCandidate headerWire).isOk = true :=
  VastitasOracle.CertificatePackages.candidate_of_stages fields identities operators""")
