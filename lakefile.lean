import Lake
open Lake DSL

package vastitas where
  version := v!"0.1.1"

-- Both build systems maintain their own input traces, including native
-- sources. Check both on every invocation, even after a nested clean.
private def buildCompiler (dir : System.FilePath) : FetchM (Job Unit) :=
  Job.async do
    proc { cmd := "lake", args := #["-d", "lean-kernel", "build", "vastitas-kernel"], cwd := dir }
    proc { cmd := "cargo", args := #["build", "--locked", "--features", "llvm-native", "--bin", "vastitas"], cwd := dir }

@[default_target]
target vastitas pkg : Unit := buildCompiler pkg.dir

lean_lib cli where
  roots := #[`cli.Main, `cli.Tests]
