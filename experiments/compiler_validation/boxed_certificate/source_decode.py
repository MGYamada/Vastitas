"""Generate the protocol-10 declaration decoder's proofs, checked by kernel evaluation."""
from fast_check import official


# The existing assembly fixtures have up to three packages and replay directly.
INLINE_PACKAGES = 3
ORACLE = "import VastitasOracle.CertificatePackages"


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


def package_modules(index, package, *, manifest_identities=False):
    """Decode the package by kernel evaluation, once, in one worker."""
    name, row, result = f"SourcePackage{index}", f"packageRow{index}", f"packageResult{index}"
    # A package of module envelopes alone has no rows to decode.
    empty = empty_package_witness(package) if manifest_identities else None
    if empty is not None:
        value, equation = empty
        decoded = (f"def packageValue{index} : Package := {value}\n"
                   f"def {result} : {{p : Package // Wire.package {row} = .ok p}} := "
                   f"⟨packageValue{index}, {equation}⟩")
    else:
        decoded = (f"def {result} : {{p : Package // Wire.package {row} = .ok p}} :=\n"
                   f"  kernel_decode% (Wire.package {row})")
        if manifest_identities:
            decoded += f"\nabbrev packageValue{index} := {result}.val"
    body = [f"def {row} : Json := {official.json_term(package)}", decoded]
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
    return name, module(ORACLE, "\n".join(body))


def declaration_modules(wire):
    """Decode each package once and check the identities and operators on the recovered program."""
    imports, rows, values, steps = [], [], [], []
    manifest_identities = len(wire["packages"]) > INLINE_PACKAGES
    for i, package in enumerate(wire["packages"]):
        yield package_modules(i, package, manifest_identities=manifest_identities)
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
    yield "SourceIdentities", module("import SourceFields",
        f"theorem identities : (Wire.reservedIdentities raw.root raw.packages).isOk = true := by {ids}")
    yield "SourceOperators", module("import SourceIdentities", """theorem operators : (Wire.operatorNames raw).isOk = true := by cbv
theorem decoded : (Wire.sourceCandidate headerWire).isOk = true :=
  VastitasOracle.CertificatePackages.candidate_of_stages fields identities operators""")
