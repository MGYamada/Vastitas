import cli.Identity

/-! Lake runs this program while it builds the compiler. -/
open Vastitas.Host

def main : List String → IO UInt32
  | ["sources", root, version] => do IO.println (← Identity.sources root version).render; return 0
  | "archives" :: files => do IO.println (← Identity.archives (files.map .mk)).render; return 0
  | _ => do
    IO.eprintln "usage: vastitas-identity sources ROOT VERSION | archives FILE.a..."
    return 1
