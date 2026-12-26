import VastitasKernel.LoweringSupport
import VastitasKernel.IndexedCoreRegression
import VastitasKernel.IndexedPackageSemanticRegression
import VastitasKernel.IndexedSourceRegression
import VastitasKernel.IndexedSourceTypeRegression
import VastitasKernel.IndexedSourceBodyRegression
import VastitasKernel.IndexedFunctionRegression
import VastitasKernel.IndexedDispatchRegression
import VastitasKernel.IndexedAuthorityRegression
import VastitasKernel.SmoothObjectRegression
import VastitasKernel.CotangentRegression
import VastitasKernel.MetricFormRegression
import VastitasKernel.ReverseCoreRegression
import VastitasKernel.FrameRegression
import VastitasKernel.SpectralRegression
import VastitasKernel.AverageRegression

open VastitasKernel
open VastitasKernel.Indexed.Core

/-! Writes the LLVM module of each native fixture for `check_indexed_native.py`.
The module printer of the compiler writes the text. -/

/-- Writes `{name}.ll`, the program of `module`, and prints the name with the
result of `main` that the LLVM semantics of the kernel gives. `compile` runs
between the check and the lowering. -/
def emit (directory name : String) (header : LLVM.TargetHeader) (module : Module)
    (compile : Typing.CheckedModule true → Except String (Typing.CheckedModule true) := pure) :
    IO Unit := do
  let .ok checked := Typing.checkModule module true
    | throw (IO.userError s!"fixture {name} rejected")
  let .ok compiled := compile checked
    | throw (IO.userError s!"fixture {name} failed its reverse compilation")
  let some code := LoweringSupport.program compiled header
    | throw (IO.userError s!"fixture {name} has no LLVM module")
  let some value := code.entryValue
    | throw (IO.userError s!"the semantics gives fixture {name} no result")
  IO.FS.writeBinFile (System.FilePath.mk directory / s!"{name}.ll") ⟨code.print.toArray⟩
  IO.println s!"{name} {value}"

def main (arguments : List String) : IO Unit := do
  let [directory, triple, layout] := arguments
    | throw (IO.userError "expected output directory, target triple and data layout")
  let bytes (text : String) := text.toUTF8.data.toList
  let some triple := LLVM.checkTargetText .triple (bytes triple) | throw (IO.userError "invalid target triple")
  let some layout := LLVM.checkTargetText .dataLayout (bytes layout) | throw (IO.userError "invalid data layout")
  let header : LLVM.TargetHeader := ⟨triple, layout⟩
  let .ok sourceFixture := VastitasKernel.Indexed.Source.Regression.sourceFixture
    | throw (IO.userError "source declaration fixture rejected")
  let .ok typeFixture := VastitasKernel.Indexed.Source.TypeRegression.typeFixture
    | throw (IO.userError "source type fixture rejected")
  let mut bodies := []
  for (name, program) in [
      ("functions", VastitasKernel.Indexed.FunctionSource.Regression.higherFixture),
      ("function_objects", VastitasKernel.Indexed.FunctionSource.Regression.indexedLambdaFixture),
      ("function_private", VastitasKernel.Indexed.FunctionSource.Regression.privateTargetFixture),
      ("function_bodies", VastitasKernel.Indexed.FunctionSource.Regression.dataProgram
        VastitasKernel.Indexed.Source.BodyFixture.packageFixture),
      ("function_scalars", VastitasKernel.Indexed.FunctionSource.Regression.dataProgram
        VastitasKernel.Indexed.Source.BodyFixture.scalarFixture),
      ("function_fields", VastitasKernel.Indexed.FunctionSource.Regression.dataProgram
        VastitasKernel.Indexed.Source.BodyFixture.multipleFixture)] do
    let .ok checked := VastitasKernel.Indexed.FunctionSource.Compiler.checkProgram program true
      | throw (IO.userError s!"fixture {name} failed source Fn checking")
    bodies := bodies ++ [(name, checked.executable.core.module)]
  for (name, program) in [
      ("dispatch", VastitasKernel.Indexed.DispatchSource.Regression.dispatchFixture),
      ("dispatch_contract", VastitasKernel.Indexed.DispatchSource.Regression.contractFixture),
      ("dispatch_nominal", VastitasKernel.Indexed.DispatchSource.Regression.nominalFixture),
      ("dispatch_pair", VastitasKernel.Indexed.DispatchSource.Regression.pairFixture)] do
    let .ok checked := VastitasKernel.Indexed.DispatchSource.checkProgram program true
      | throw (IO.userError s!"fixture {name} failed source dispatch checking")
    bodies := bodies ++ [(name, checked.executable.core.module)]
  for (name, program) in [
      ("authority", VastitasKernel.Indexed.AuthoritySource.Regression.authorityFixture),
      ("authority_transfer", VastitasKernel.Indexed.AuthoritySource.Regression.transferFixture),
      ("authority_repaired", VastitasKernel.Indexed.AuthoritySource.Regression.repairedFixture),
      ("authority_empty", VastitasKernel.Indexed.AuthoritySource.Regression.emptyAssemblyFixture)] do
    let .ok checked := VastitasKernel.Indexed.AuthoritySource.checkProgram program true
      | throw (IO.userError s!"fixture {name} failed indexed authority checking")
    bodies := bodies ++ [(name, checked.executable.core.module)]
  for (name, module) in [("package", Regression.packageFixture),
      ("primitives", Regression.primitiveFixture), ("scalar", Regression.scalarFixture),
      ("global_witness", PackageSemanticRegression.globalWitnessFixture),
      ("opened_object", PackageSemanticRegression.escapedObjectFixture),
      ("multiple_fields", PackageSemanticRegression.multipleFieldsFixture),
      ("source_declarations", sourceFixture), ("source_types", typeFixture),
      ("smooth_programs", VastitasKernel.Indexed.SmoothObjectRegression.smoothFixture),
      ("smooth_cotangent_programs", VastitasKernel.Indexed.CotangentRegression.cotangentFixture),
      ("smooth_metric_programs", VastitasKernel.Indexed.MetricFormRegression.metricFixture),
      ("frame_programs", VastitasKernel.Indexed.FrameRegression.frameFixture),
      ("spectral_programs", VastitasKernel.Indexed.SpectralRegression.spectralFixture),
      ("spectral_average_programs", VastitasKernel.Indexed.AverageRegression.averageFixture)] ++ bodies do
    emit directory name header module
  -- Compiled reverse Core (#623): the reverse sites compiled into Core, checked
  -- again and validated, then lowered.
  for (name, module) in [
      ("smooth_reverse_programs", VastitasKernel.Indexed.CotangentRegression.cotangentFixture),
      ("smooth_reverse_extended", VastitasKernel.Indexed.Core.ReverseCoreRegression.extendedFixture),
      ("spectral_reverse_programs", VastitasKernel.Indexed.SpectralRegression.spectralFixture)] do
    emit directory name header module fun checked =>
      (Reverse.compile checked).map (·.core) |>.mapError (·.message)
