import Lean.Data.Json
import VastitasKernel.IndexedPrimitiveFamilies

/-! # The indexed primitives that the kernel admits

Prints `families` (`VastitasKernel/IndexedPrimitiveFamilies.lean`) as one line
of JSON, `[{"op", "fields": [{"name", "kind"}]}]`, in the order of `families`,
with the fields in wire order and each kind spelled by `Source.WireKind.wire`.
`scripts/check_primitive_table.py` compares it with the table of the frontend.
The script adds no declaration to the kernel and no trusted code. -/

open Lean VastitasKernel.Indexed

private def fieldJson (field : WireField) : Json :=
  Json.mkObj [("name", Json.str field.name), ("kind", Json.str field.kind.wire)]

private def familyJson (family : PrimitiveFamily) : Json :=
  Json.mkObj [
    ("op", Json.str family.op),
    ("fields", Json.arr (family.fields.map fieldJson).toArray)]

#eval IO.println (Json.arr (families.map familyJson).toArray).compress
