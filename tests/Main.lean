import tests.common
import tests.compiler
import tests.diagnostic_names
import tests.driver_hardening
import tests.driver_issues
import tests.examples
import tests.flat_frontend
import tests.frontend_diagnostics
import tests.function_revision
import tests.function_revision_cli
import tests.generative_packages
import tests.input_safety
import tests.internal_lean_audit
import tests.kernel_review
import tests.llvm_migration
import tests.named_causes
import tests.namespace_scaling
import tests.namespaces
import tests.native_build_concurrency
import tests.native_build_identity
import tests.package_frontend
import tests.package_scaling
import tests.packages
import tests.process
import tests.protocol_epoch
import tests.protocol_shape
import tests.rejected_diagnostics
import tests.resolver_scaling
import tests.resource_call_diagnostics
import tests.resource_diagnostics
import tests.resource_init_diagnostics
import tests.usability
import tests.usability_kernel
import tests.verification

/-! The test program `vastitas-tests`, which `lake test` builds and runs. -/

def main (arguments : List String) : IO UInt32 := Vastitas.Test.Harness.main all_tests% arguments
