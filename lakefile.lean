import Lake
open Lake DSL

package vastitas where
  version := v!"0.1.5"

-- Both build systems maintain their own input traces, including native
-- sources. Check both on every invocation, even after a nested clean.
private def buildCompiler (dir : System.FilePath) : FetchM (Job Unit) :=
  Job.async do
    proc { cmd := "lake", args := #["-d", "lean-kernel", "build", "vastitas-kernel"], cwd := dir }
    -- A second Lake build must ignore the Cargo tests' target directory.
    proc { cmd := "cargo", cwd := dir
           args := #["build", "--locked", "--release", "--target-dir", "target/lake",
                     "--features", "llvm-native", "--bin", "vastitas"] }

@[default_target]
target vastitas pkg : Unit := buildCompiler pkg.dir

lean_lib cli where
  -- Generate runs only inside build.rs with a private Cargo output path.
  roots := #[`cli.Platform, `cli.Process, `cli.Files, `cli.Kernel, `cli.Frontend, `cli.Json,
             `cli.Sha256, `cli.Toolchain, `cli.Verification, `cli.Host, `cli.Audit, `cli.Main]

/-- The recorded proof modules that `cli.Tests.Generator` compares. -/
input_dir proofFixtures where
  path := "tests/fixtures/verification"
  filter := .extension "json"
  text := true

lean_lib cliTests where
  roots := #[`cli.Tests]
  needs := #[proofFixtures]
