import cli.Build.Inputs

/-! The OpenBLAS of a numerical program: the prefix that the command names, or
the one that a binary distribution brings. Its launcher names that prefix and
the digests of its files in the environment. -/
namespace Vastitas.Host.Build.OpenBLAS

private def files := #["include/cblas.h", "include/openblas_config.h", "lib/libopenblas.a"]

structure Provider where
  prefix_ : Path
  bundled : Bool

/-- The provider of a build. Only a program with a GEMM operation gets the
bundled one. -/
def select (explicit : Option Path) (required : Bool) : IO (Option Provider) := do
  let installed ← if required then env "VASTITAS_BUNDLED_OPENBLAS" else pure none
  let installed := installed.filter (!·.isEmpty)
  let some prefix_ := explicit <|> installed | return none
  let some installed := installed | return some ⟨prefix_,false⟩
  if prefix_ == installed then return some ⟨prefix_,true⟩
  let same ← (do return (← stat prefix_).id == (← stat installed).id : IO Bool).toBaseIO
  return some ⟨prefix_, same.toOption == some true⟩

/-- The digests that the launcher requires. A distribution without them selects
only the prefix. -/
private def pins : IO (Option (Array Json)) := do
  let some text ← env "VASTITAS_BUNDLED_OPENBLAS_SHA256" | return none
  let record := (Json.parseRange text 0 text.size).toOption.getD .null
  let digests := files.map record.get
  unless record.hasFields files.toList && digests.all (·.str?.isSome) do
    fail "E_BUILD: invalid bundled OpenBLAS SHA-256 identities"
  return digests

/-- Copy the headers and the archive below `openblas` in the directory. -/
def Provider.stage (p : Provider) (s : Stage) : IO Stage := do
  let pins ← if p.bundled then pins else pure none
  for directory in ["openblas", "openblas/include", "openblas/lib"] do
    context (Files.makeDirectory (s.path directory)) fun _ =>
      "E_BUILD: cannot create private OpenBLAS directory"
  let mut s := s
  for name in files, i in [0:files.size] do
    let source := join p.prefix_ name
    let staging := fun _ : Unit => s!"E_BUILD: cannot stage OpenBLAS input {shown source}"
    let (next,digest) ← context (s.copy source name "OpenBLAS input" "openblas/") staging
    if pins.any (·[i]! != .str digest) then
      fail s!"{staging ()}: bundled OpenBLAS component checksum mismatch"
    s := next
  return s

end Vastitas.Host.Build.OpenBLAS
