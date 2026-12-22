import Lean.Data.Json
import cli.Frontend.Indexed

/-! # The indexed primitives that the frontend reads

Prints `primitives` (`cli/Frontend/Indexed.lean`) in the format of
`scripts/primitive_table.lean`. `scripts/check_primitive_table.py` compares
both. -/

open Lean Vastitas.Frontend

private def fieldJson (argument : PrimitiveArgument) : Json :=
  let (name, kind) := match argument with
    | .path name | .select name .. => (name, "path")
    | .object name => (name, "object_type")
    | .coordinate name | .basis name => (name, "coordinate")
    | .polynomial name | .element name _ => (name, "polynomial")
    | .natural name => (name, "natural")
    | .mode name => (name, "pullback_mode")
  Json.mkObj [("name", Json.str name), ("kind", Json.str kind)]

#eval IO.println (Json.arr (primitives.map fun (op, arguments) => Json.mkObj [
  ("op", Json.str op), ("fields", Json.arr (arguments.map fieldJson).toArray)]).toArray).compress
