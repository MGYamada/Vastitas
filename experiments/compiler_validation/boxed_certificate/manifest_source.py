"""Generate bounded proofs of the public manifest reader's proposed cursor transitions."""
import json

from fast_check import official, require


STEPS_PER_MODULE = 8
FIELDS = ("name", "version", "edition")
TABLE_FORMS = ("implicitParent", "header", "dotted", "inlineTable")


def strings(values):
    require(isinstance(values, list) and all(isinstance(s, str) for s in values), "invalid TOML path")
    return "[" + ", ".join(map(official.lean_string, values)) + "]"


def written(value):
    text, start, stop = value
    require(isinstance(text, str) and type(start) is int and type(stop) is int and 0 <= start <= stop,
            "invalid manifest value or span")
    return f"⟨{official.lean_string(text)}, {start}, {stop}⟩"


def field_term(field):
    if isinstance(field, str):
        require(field in ("root", "package", "name", "version", "edition", "sourceRoot", "dependencies", "geometry"),
                "unknown manifest field")
        return "." + field
    tag, value = field
    if tag in ("dependency", "dependencyPath"):
        return f".{tag} {written(value)}"
    if tag == "setting" and isinstance(value, str):
        return ".setting " + official.lean_string(value)
    require(tag == "role", "unknown manifest field")
    return ".role " + strings(value)


def cursor_fields(row, values, retained, lines, index):
    fields = ["tableField := " + field_term(row["tableField"]),
              "inlineTables := [" + ", ".join(map(field_term, row["inlineTables"])) + "]"]
    if "tables" in row:
        table = retained.get("tables", "({} : Tables)")
        for path, form in row["tables"]:
            require(form in TABLE_FORMS, "unknown manifest table form")
            table = f"({table}.insert {strings(path)} .{form})"
        retained["tables"] = f"tables{index}"
        lines.append(f"def tables{index} : Tables := {table}")
    if "tables" in retained:
        fields.append("tables := " + retained["tables"])
    if "dependency" in row:
        alias, value = row["dependency"]
        require(isinstance(alias, str), "invalid dependency alias")
        dep = "none" if value is None else f"(some ⟨{written(value[0])}, {written(value[1])}⟩)"
        deps = retained.get("deps", "({} : Std.TreeMap String (Option Dependency))")
        retained["deps"] = f"deps{index}"
        lines.append(f"def deps{index} := {deps}.insert {official.lean_string(alias)} {dep}")
    if "geometry" in row:
        roles = ", ".join(f"({strings(k)}, {written(v)})" for k, v in row["geometry"])
        retained["geometry"] = f"geometry{index}"
        lines.append(f"def geometry{index} : List (List String × Written) := [{roles}]")
    declarations = []
    if "deps" in retained:
        declarations.append("deps := " + retained["deps"])
    if "geometry" in retained:
        declarations.append("geometry := some " + retained["geometry"])
    if declarations:
        fields.append("decls := { " + ", ".join(declarations) + " }")
    for field in FIELDS:
        if field in row:
            require(field not in values and isinstance(row[field], str), "repeated or invalid manifest value")
            values[field] = row[field]
            lines.append(f"def value_{field} : String := {official.lean_string(row[field])}")
        if field in values:
            fields.append(f"{field} := some value_{field}")
    for flag in ("hasSourceRoot", "endValue"):
        require(type(row[flag]) is bool, "invalid manifest cursor flag")
        if row[flag]:
            fields.append(f"{flag} := true")
    return "{ " + ", ".join(fields) + " }"


def modules(predecessor, trace_path, ordinal, size, reader, budget_proof):
    """Consume the native cursor proposals once. Each Lean equation checks one proposal."""
    scope = f"Manifest{ordinal}"
    budget = size + 2

    def render(imported, lines):
        return "\n".join([f"import {imported}", "import VastitasOracle.ManifestCursor",
                          "set_option autoImplicit false", "set_option Elab.async false",
                          "set_option maxRecDepth 65536", "set_option maxHeartbeats 8000000",
                          f"namespace VastitasProof.{scope}",
                          "open VastitasKernel.ManifestMetadata VastitasOracle.ManifestCursor",
                          *lines, f"end VastitasProof.{scope}", ""])

    with trace_path.open() as proposals:
        initial = json.loads(next(proposals))
        require(type(initial) is int and 0 <= initial <= size, "invalid initial manifest position")
        lines = [f"abbrev file := expectedFiles{ordinal}[{ordinal - 1}]'(by decide)",
                 "abbrev physical : String := file.text",
                 *reader,
                 "def s0 : Cursor := {}",
                 f"theorem scanned0 : Cursor.scan physical {budget} s0 ⟨{initial}⟩ = "
                 f"Cursor.scan physical {budget} s0 ⟨{initial}⟩ := rfl"]
        values, retained = {}, {}
        pos = initial
        start = count = 0
        for line in proposals:
            row = json.loads(line)
            stop = row["stop"]
            require(type(stop) is int and pos <= stop <= size and count < budget, "invalid manifest position")
            if "cursor" not in row:
                require(stop == size and not proposals.readline(), "manifest trace must finish at EOF")
                break
            require(pos < stop, "yielding manifest transition must advance")
            count += 1
            term = cursor_fields(row["cursor"], values, retained, lines, count)
            lines.append(f"def s{count} : Cursor := {term}")
            lines.append(f"theorem step{count} : Cursor.step physical s{count-1} ⟨{pos}⟩ = "
                         f"some (.yield s{count}, ⟨{stop}⟩) := by unfold Cursor.step; rw [reader]; with_unfolding_all rfl")
            pos = stop
            if count % STEPS_PER_MODULE == 0:
                lines.extend(prefix(start, count, initial, pos, budget))
                module = f"{scope}Steps{count}"
                yield module, render(predecessor, lines)
                predecessor = module
                start = count
                lines.clear()
        else:
            raise ValueError("incomplete manifest cursor trace")
        if start != count:
            lines.extend(prefix(start, count, initial, pos, budget))
        require(all(k in values and values[k] == row[k] for k in FIELDS), "inconsistent final manifest fields")
        meta = "⟨value_name, value_version, value_edition⟩"
        lines.extend([
            f"theorem eof : Cursor.step physical s{count} ⟨{pos}⟩ = some (.done s{count}, ⟨{stop}⟩) "
            ":= by unfold Cursor.step; rw [reader]; with_unfolding_all rfl",
            f"theorem parsed : read? physical = some {meta} := ",
            f"  readMetadataFields (metadata := {meta})",
            f"    (by unfold Cursor.start?; rw [reader]; with_unfolding_all rfl) ({budget_proof})",
            f"    (scanned{count}.trans (doneStep (n := {budget-count-1}) eof))",
            "    (by unfold Cursor.document?; rw [reader]; with_unfolding_all rfl)",
        ])
        yield f"{scope}Reader", render(predecessor, lines)


def prefix(start, count, initial, stop, budget):
    lines = [f"theorem scanned{count} : Cursor.scan physical {budget} s0 ⟨{initial}⟩ = "
             f"Cursor.scan physical {budget-count} s{count} ⟨{stop}⟩ := by",
             f"  refine scanned{start}.trans ?_"]
    for index in range(start + 1, count):
        lines.append(f"  refine (yieldStep (n := {budget-index}) step{index}).trans ?_")
    lines.append(f"  exact yieldStep (n := {budget-count}) step{count}")
    return lines
