import tests.common
import tests.process
import tests.verification

/-! The test program `vastitas-tests`, which `lake test` builds and runs. -/

def main (arguments : List String) : IO UInt32 := Vastitas.Test.Harness.main all_tests% arguments
