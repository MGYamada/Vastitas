import tests.common
import tests.driver_hardening
import tests.driver_issues
import tests.input_safety
import tests.internal_lean_audit
import tests.kernel_review
import tests.llvm_migration
import tests.native_build_concurrency
import tests.native_build_identity
import tests.process
import tests.protocol_epoch
import tests.protocol_shape
import tests.verification

/-! The test program `vastitas-tests`, which `lake test` builds and runs. -/

def main (arguments : List String) : IO UInt32 := Vastitas.Test.Harness.main all_tests% arguments
