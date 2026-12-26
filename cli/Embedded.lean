import cli.Json
import cli.Platform

/-! What Lake embeds in the compiler (`cli/embedded.c`): the runtime archives of
a build and the identity of the sources that the compiler was built from. -/
namespace Vastitas.Host.Embedded

@[extern "vastitas_embedded_identity"] private opaque identityFile : BaseIO ByteArray
/-- The checked storage calls and the GEMM entry points, as an archive. -/
@[extern "vastitas_embedded_storage"] opaque storageArchive : BaseIO ByteArray
/-- The compiled runtime modules of the indexed primitives, as an archive. -/
@[extern "vastitas_embedded_primitive"] opaque primitiveArchive : BaseIO ByteArray

/-- `cli/Identity/Main.lean` writes it while Lake builds the compiler. -/
structure Identity where
  version : String
  /-- The directory of the sources. -/
  directory : Path
  /-- The files that the kernel executable is made from, and their digest. -/
  kernelFiles : Array Path
  kernelSources : String
  /-- The digest of the sources of the proof oracle, empty when the compiler was
  built without them and without their recorded digest. -/
  oracleSources : String

def Identity.json (id : Identity) : Json := .obj #[
  ("version", .str id.version), ("directory", .str (lossy id.directory)),
  ("kernel_files", .arr (id.kernelFiles.map (.str <| lossy ·))),
  ("kernel_sources", .str id.kernelSources), ("oracle_sources", .str id.oracleSources)]

def identity : IO Identity := do
  let some id := read (← identityFile) | fail "E_BACKEND: invalid build identity"
  return id
where
  read (b : ByteArray) : Option Identity := do
    let record ← (Json.parseRange b 0 b.size).toOption
    let text := fun key => (record.get key).str?
    let .arr files := record.get "kernel_files" | none
    return {
      version := ← text "version", directory := (← text "directory").toUTF8
      kernelFiles := ← files.mapM fun file => file.str?.map String.toUTF8
      kernelSources := ← text "kernel_sources", oracleSources := ← text "oracle_sources" }

end Vastitas.Host.Embedded
