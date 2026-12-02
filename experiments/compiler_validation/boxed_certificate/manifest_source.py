"""Generate bounded proofs of the public manifest reader's proposed cursor transitions."""
import json

from fast_check import official, require


STEPS_PER_MODULE = 8
FIELDS = ("name", "version", "edition")
TABLE_FORMS = ("implicitParent", "header", "dotted", "inlineTable")


def cursor_fields(row, values, lines):
    table = row["table"]
    require(table is None or table in TABLE_FORMS, "unknown manifest table form")
    flags = ("inPackage", "inlinePackage", "hasSourceRoot", "endValue")
    require(all(type(row[k]) is bool for k in flags), "invalid manifest cursor flags")
    fields = ["tableField := " + (".package" if row["inPackage"] else ".root"),
              "inlineTables := " + ("[.package]" if row["inlinePackage"] else "[]")]
    if table is not None:
        fields.append(f'tables := ({{}} : Tables).insert ["package"] .{table}')
    for field in FIELDS:
        if field in row:
            require(field not in values and isinstance(row[field], str), "repeated or invalid manifest value")
            values[field] = row[field]
            lines.append(f"def value_{field} : String := {official.lean_string(row[field])}")
        if field in values:
            fields.append(f"{field} := some value_{field}")
    for flag in ("hasSourceRoot", "endValue"):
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
        values = {}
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
            term = cursor_fields(row["cursor"], values, lines)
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
            f"  readMetadata (doc := ⟨{meta}, {{}}, none⟩)",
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
