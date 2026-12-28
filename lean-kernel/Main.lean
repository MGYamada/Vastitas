import VastitasKernel.ResourceProtocol
import VastitasKernel.Effects.LLVM
import VastitasKernel.LLVM.Emission
import VastitasKernel.WireScan
import VastitasKernel.BuildIdentity
import VastitasKernel.MidIR.Dump
import VastitasKernel.MidIR.Registry
import VastitasKernel.LLVM.Census

open VastitasKernel

private inductive Action where
  | check | entry | revision | census
  | llvm (header : LLVM.TargetHeader) (requireExecutable proofInput : Bool)
  | midir (header : LLVM.TargetHeader)

private def action : List String → Except Diagnostic Action
  | [] | ["check"] => .ok .check
  | ["check-entry"] => .ok .entry
  | ["function-revision"] => .ok .revision
  | ["census"] => .ok .census
  | [mode, triple, layout] => do
    unless mode == "llvm-check" || mode == "llvm-build" || mode == "llvm-proof-input" || mode == "midir-dump" do
      throw {code := "E_ARGUMENT", message := "unknown kernel action"}
    let some t := LLVM.checkTargetText .triple triple.toUTF8.data.toList
      | throw {code := "E_ARGUMENT", message := "invalid LLVM target triple"}
    let some l := LLVM.checkTargetText .dataLayout layout.toUTF8.data.toList
      | throw {code := "E_ARGUMENT", message := "invalid LLVM data layout"}
    if mode == "midir-dump" then return .midir ⟨t,l⟩
    return .llvm ⟨t,l⟩ (mode == "llvm-build") (mode == "llvm-proof-input")
  | _ => .error {code := "E_ARGUMENT", message :=
      "usage: vastitas-kernel [check|check-entry|function-revision|census] or [llvm-check|llvm-build|llvm-proof-input|midir-dump] TRIPLE LAYOUT"}

private def llvmResponse (header : LLVM.TargetHeader) (kind : String)
    (runtime omitted unreachable : List String) (originals : Array Nat)
    (loops stops externalCells : Bool) (text : String) : Lean.Json :=
  successJson.setObjVal! "llvm" <| Lean.Json.mkObj [
    ("kind", kind), ("runtime", .arr (runtime.map Lean.toJson).toArray),
    ("omitted", .arr (omitted.map Lean.toJson).toArray),
    ("unreachable", .arr (unreachable.map Lean.toJson).toArray),
    ("originals", Lean.toJson originals),
    ("loops", loops), ("stops", stops), ("external_cells", externalCells), ("ir", text),
    ("triple", String.ofList (header.triple.bytes.map fun b => Char.ofNat b.toNat)),
    ("layout", String.ofList (header.dataLayout.bytes.map fun b => Char.ofNat b.toNat)),
    ("verification_endpoint", "modeled-llvm-bytes"), ("verifier", "compiled-lean-checker"),
    ("official_kernel_checked", false), ("native_generated", false)]

/-- The revision retains the complete input, including the token table.
Its indexed specialization fields come from the checked dependencies. -/
private def effectsRevision (j : Lean.Json) : Lean.Json :=
  match ResourceSource.Wire.checkEffects j false with
  | .error d => failureJson d
  | .ok receipt =>
    let artifact := ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput j) receipt.source.dependencies.checked
    if ResourceSource.FunctionRevision.bounded artifact then
      successJson.setObjVal! "function_revision" artifact
    else failureJson {code := "E_LIMIT", message := "function revision exceeds its 64 MiB output limit"}

/-- An effect entry cannot be proved by checking its header projection. -/
private def effects (mode : Action) (j : Lean.Json) : Lean.Json :=
  match mode with
  | .check | .entry =>
    let requireMain := match mode with | .entry => true | _ => false
    match ResourceSource.Wire.checkEffects j requireMain with
    | .error d => failureJson d
    | .ok _ => successJson
  | .llvm header _ false =>
    match Effects.Native.check j header with
    | .error d => failureJson d
    | .ok artifact => llvmResponse header "program" ["exact", "stdio"] [] [] #[] false false false artifact.text
  | _ => failureJson {code := "E_UNSUPPORTED", message :=
      "effect programs do not yet support MidIR inspection or proof input"}

private def process (mode : Action) (input : String) : Lean.Json := Id.run do
  if let .error message := WireScan.scan input then
    return failureJson { code := "E_PROTOCOL", message }
  let parsed := Lean.Json.parse input
  match parsed with
  | .error message => return failureJson { code := "E_PROTOCOL", message }
  | .ok json =>
    let .ok version := json.getObjValAs? Nat "version"
      | return failureJson { code := "E_PROTOCOL", message := "IR version must be a natural number" }
    -- The version comes first: a request of any other version is never read
    -- under the schema of this one (#533).
    unless version == currentProtocol do
      return failureJson { code := "E_PROTOCOL", message := unsupportedProtocolVersion version } version
    let acknowledge (response : Lean.Json) :=
      if (json.getObjVal? "expected_function_revision").isOk &&
          (response.getObjVal? "ok").toOption == some (.bool true) then
        response.setObjVal! "function_revision_matched" true else response
    let mut checked := json
    if (json.getObjVal? "effects").isOk then
      if let .revision := mode then return acknowledge (effectsRevision json)
      match ResourceSource.Wire.hasSurfaceEntry json with
      | .error message => return failureJson { code := "E_PROTOCOL", message }
      | .ok true => return acknowledge (effects mode json)
      | .ok false =>
        -- Only dependencies contain quoted syntax. Check every one before
        -- passing the exact projection to the ordinary entry compiler.
        match ResourceSource.Wire.checkEffects json false with
        | .error d => return failureJson d
        | .ok receipt =>
          match mode with
          | .llvm _ _ true =>
            if (json.getObjVal? "expected_function_revision").isOk then
              return failureJson {code := "E_ARGUMENT", message := "proof input requires the original compilation request"}
            if let .error d := ResourceSource.Wire.dependencySource receipt then return failureJson d
          | _ => pure ()
          checked := receipt.source.input.projection
    let json := checked
    match mode with
    | .llvm header requireExecutable proofInput =>
      if proofInput && (json.getObjVal? "expected_function_revision").isOk then
        return failureJson {code := "E_ARGUMENT", message := "proof input requires the original compilation request"}
      match LLVM.Emission.check json header requireExecutable with
      | .error d => return failureJson d
      | .ok artifact =>
        let response := llvmResponse header artifact.kind artifact.runtime artifact.omitted artifact.unreachable
          artifact.originals artifact.loops artifact.stops artifact.externalCells artifact.text
        if proofInput then
          let some fields := ResourceSource.FunctionRevision.derivedFields? artifact.revision
            | return failureJson {code := "E_PROTOCOL", message := "invalid LLVM artifact revision"}
          return response.setObjVal! "function_revision" fields
        return acknowledge response
    | .midir header =>
      -- The dumps of the modules behind the checked preview output. Each one
      -- reads back as the same module; neither carries acceptance authority.
      match LLVM.Emission.check json header false with
      | .error d => return failureJson d
      | .ok output =>
        let (opt, exe) := output.midir
        let (some _, some _) := (MidIR.Dump.print opt, MidIR.Dump.print exe)
          | return failureJson {code := "E_LIMIT", message :=
              s!"MidIR dump exceeds its {MidIR.Dump.maxBytes}-byte or {MidIR.Dump.maxDepth}-level bound"}
        let (some optimization, some execution) := (MidIR.Dump.roundTrips opt, MidIR.Dump.roundTrips exe)
          | return failureJson {code := "E_INTERNAL_DUMP", message := "a MidIR dump does not read back as its module"}
        -- The registry tags both modules use: an observation for the
        -- coverage fixtures, with no more authority than the dumps.
        let tags := (MidIR.Registry.moduleTags opt ++ MidIR.Registry.moduleTags exe).mergeSort
          (fun a b => decide (a ≤ b)) |>.eraseDups
        -- The kernel constructors of the checked input (`LLVM.Census`), an
        -- observation of the same kind.
        let some origins := LLVM.Census.census output MidIR.Dump.maxBytes
          | return failureJson {code := "E_LIMIT", message :=
              s!"the constructor census exceeds its {MidIR.Dump.maxBytes}-byte bound"}
        return acknowledge <| successJson.setObjVal! "midir"
          (Lean.Json.mkObj [("optimization", optimization), ("execution", execution),
            ("tags", Lean.toJson tags), ("origins", Lean.toJson origins)])
    | .census =>
      -- The constructors of a checked input whatever the LLVM preview
      -- decides (`LLVM.Census.checked`): an observation for the rejected
      -- rows of the coverage ledger, with no acceptance authority.
      match LLVM.Census.checked json MidIR.Dump.maxBytes with
      | .error d => return failureJson d
      | .ok none => return failureJson {code := "E_LIMIT", message :=
          s!"the constructor census exceeds its {MidIR.Dump.maxBytes}-byte bound"}
      | .ok (some origins) =>
        return acknowledge <| successJson.setObjVal! "census"
          (Lean.Json.mkObj [("origins", Lean.toJson origins)])
    | .entry =>
      match ResourceSource.Wire.check json true with
      | .error diagnostic => return failureJson diagnostic
      | .ok _ => return acknowledge successJson
    | .check | .revision =>
      match ResourceSource.Wire.check json false with
      | .error diagnostic => return failureJson diagnostic
      | .ok input =>
        if let .revision := mode then
          let artifact := ResourceSource.FunctionRevision.artifact (ResourceSource.Wire.revisionInput json) input.checked
          unless ResourceSource.FunctionRevision.bounded artifact do
            return failureJson { code := "E_LIMIT", message := "function revision exceeds its 64 MiB output limit" }
          return acknowledge <| successJson.setObjVal! "function_revision" artifact
        return acknowledge successJson

/-- Stop reading past the byte bound, so an oversized request is never
buffered whole; `main` then answers it with `E_PROTOCOL`. -/
private partial def readBounded (stream : IO.FS.Stream) (limit : Nat) (data : ByteArray) : IO ByteArray := do
  if data.size > limit then return data
  let chunk ← stream.read 65536
  if chunk.isEmpty then return data
  readBounded stream limit (data ++ chunk)

/-- Every response identifies this build: the digest of `Main`, of its kernel
imports and of the compiler limits, and the Lean version. See
`VastitasKernel.BuildIdentity`. -/
private def identity : Lean.Json :=
  Lean.Json.mkObj [("sources", Lean.Json.str kernel_source_digest%), ("lean", Lean.Json.str Lean.versionString)]

private def respond (output : IO.FS.Stream) (response : Lean.Json) : IO Unit :=
  output.putStrLn (response.setObjVal! "kernel" identity).compress

def main (args : List String) : IO UInt32 := do
  let output ← IO.getStdout
  let mode ← match action args with
    | .ok mode => pure (some mode)
    | .error d => respond output (failureJson d); pure none
  let some mode := mode | return 1
  let limit := ({} : WireScan.Bounds).bytes
  let response ← try
    let data ← readBounded (← IO.getStdin) limit .empty
    if data.size > limit then
      pure (failureJson { code := "E_PROTOCOL", message := s!"IR input exceeds {limit} bytes" })
    else match String.fromUTF8? data with
      | some input => pure (process mode input)
      | none => pure (failureJson { code := "E_PROTOCOL", message := "cannot read UTF-8 IR input: invalid UTF-8" })
  catch error =>
    pure (failureJson { code := "E_PROTOCOL", message := s!"cannot read UTF-8 IR input: {error}" })
  respond output response
  match response.getObjValAs? Bool "ok" with
  | .ok true => return 0
  | _ => return 1
