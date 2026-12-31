import cli.Frontend.Packages
import cli.Frontend.Resolve
import cli.Frontend.Wire

/-! The only entry points of the frontend. Both read the files of a program
from the disk and write one kind of request. Physical files occupy disjoint
byte ranges separated by one unused byte. Never concatenate their source text. -/
namespace Vastitas.Frontend

structure Compiled where
  /-- The files that the program was made from, without their texts. -/
  inputs : Inputs
  request : ByteArray
  /-- A function of the program has output statements. -/
  observed : Bool

private def compile (inputs : Inputs) (program : Wire.Program) : IO Compiled := do
  Host.checkInterrupt
  let request ← inputs.accept (Wire.request program)
  let observed := program.packages.any fun p => p.modules.any fun m =>
    m.functions.any (!·.observations.isEmpty)
  let files := inputs.files.map ({ · with text := "", surface := none })
  return { inputs := { inputs with files }, request, observed }

/-- The identity that the kernel reserves for a flat unit, which it reads as
the package `legacy_flat`. -/
def flatPackage := "vastitas:compat:flat"

/-- Shared routing and elaboration of an in-memory flat unit without dependencies.
A proof consumer that only supports ordinary Core must reject a surface entry
before constructing a request for the wrong checker. -/
def compileFlatInputs (inputs : Inputs) (allowSurface := true) : IO Compiled := do
  -- The files share one scope, so a declaration of any file counts for all.
  let own := Thunk.mk fun _ => .ofArray (inputs.files.flatMap (Surface.declared ·.toSource))
  if inputs.files.any (Surface.needed ·.toSource {own := some own}) then
    unless allowSurface do
      Host.fail "E_UNSUPPORTED: VDTS cannot certify a token-based surface program"
    let files ← inputs.files.mapM fun f => inputs.accept (Surface.read f flatPackage #[])
    let entry := files[0]!
    -- The one module of the unit holds the functions that the ordinary
    -- grammar reads of the files.
    let module ← inputs.accept (Surface.parseFlatShared limits files {own := some own})
    let package : Package := { source := flatPackage, name := "legacy_flat", version := "1.0.0",
                               edition, modules := #[module] }
    return ← compile { inputs with files } ⟨Host.lossy entry.path, entry, files, #[package], false⟩
  let module ← match parse limits (inputs.files.map File.toSource) with
    | .ok module => pure module
    | .error errors => Host.fail ("\n".intercalate (errors.toList.map inputs.diagnostic))
  let entry := inputs.files[0]!
  let package := { source := flatPackage, name := "legacy_flat", version := "1.0.0", edition,
                   modules := #[module] }
  let file := Host.lossy entry.path
  compile inputs ⟨file, entry, inputs.files, #[package], true⟩

private def compileLoaded (inputs : Inputs) (packages : Array Package) : IO Compiled := do
  let root := packages.back!
  -- The span of a root module starts at the first token of its file, or at
  -- the end of an empty one. An inline module can stand before it in the array
  -- and in another file.
  let top := (root.modules.find? (·.path.isEmpty)).get!
  let entry := inputs.fileAt top.span.start
  -- A generated root stands before files with macros or IO.
  let ordinary := entry.surface.isNone && !entry.synthetic
  compile inputs ⟨root.source, entry, inputs.files, packages, ordinary && legacyGeometry packages⟩

/-- A program without a manifest: the input file and the files of `--lib`. -/
def compileFlat (paths : Array FilePath) (output : Option FilePath) (deps : Array FilePath := #[]) :
    IO Compiled := do
  let output ← output.bindM Host.Files.inspect
  if !deps.isEmpty then
    let (inputs, packages) ← Packages.flat paths deps output
    return ← compileLoaded inputs packages
  let mut inputs : Inputs := {}
  let mut seen : Std.HashSet FilePath := {}
  for path in paths do
    unless Inputs.named path do
      Host.fail s!"E_INPUT: source filename must have the .vast extension: {Host.shown path}"
    let canonical ← Inputs.canonical path
    if seen.contains canonical then
      Host.fail s!"E_INPUT: source file supplied more than once: {Host.shown path}"
    seen := seen.insert canonical
    inputs ← inputs.add output path canonical
  compileFlatInputs inputs

/-- The program of a manifest with all its path dependencies. -/
def compilePackages (manifest : FilePath) (output : Option FilePath) :
    IO Compiled := do
  let (inputs, packages) ← Packages.load manifest (← output.bindM Host.Files.inspect)
  compileLoaded inputs packages

end Vastitas.Frontend
