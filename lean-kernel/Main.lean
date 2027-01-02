import VastitasKernel.TypeChecker
import VastitasKernel.Effects.LLVM
import VastitasKernel.LLVM.Emission
import VastitasKernel.LLVM.Callees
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

private def Action.goal : Action → ResourceSource.Wire.Goal
  | .check => .check
  | .entry => .entry
  | .revision => .revision
  | .llvm _ _ false => .native
  | .llvm _ _ true => .proof
  | .midir _ | .census => .inspect

private def responseOf {json header} (artifact : LLVM.Emission.Output json header) : Lean.Json :=
  llvmResponse header artifact.kind artifact.runtime artifact.omitted artifact.unreachable
    artifact.originals artifact.loops artifact.stops artifact.externalCells artifact.text

private def answer (json : Lean.Json) (acknowledge : Lean.Json → Lean.Json) :
    (mode : Action) → (typed : ResourceSource.Wire.TypedProgram json mode.goal) →
    ResourceSource.Wire.typeCheck json mode.goal = .ok typed → Lean.Json
  | .check, _, _ | .entry, _, _ => acknowledge successJson
  | .revision, typed, _ => Id.run do
    let artifact := ResourceSource.FunctionRevision.artifact
      (ResourceSource.Wire.revisionInput json) typed.request.checked
    unless ResourceSource.FunctionRevision.bounded artifact do
      return failureJson {code := "E_LIMIT", message := "function revision exceeds its 64 MiB output limit"}
    return acknowledge <| successJson.setObjVal! "function_revision" artifact
  | .llvm header requireExecutable false, typed, checked => Id.run do
    match selected : typed.effects with
    | some m =>
      let program (callees : Effects.Native.Callees) (extend : Lean.Json → Lean.Json) := Id.run do
        match Effects.Native.emitChecked checked selected header callees with
        | .error d => return failureJson d
        | .ok a =>
          let runtime := ["exact", "stdio"] ++ (if callees.primitives then ["primitive"] else [])
          return acknowledge (extend (llvmResponse header "program" runtime [] [] #[] false false false a.text))
      if m.externals.isEmpty then return program {} id
      -- The functions of ordinary modules that the program calls are one more
      -- module, made by the ordinary emitter from the request that the
      -- ordinary checker accepted. The driver links both.
      match LLVM.Callees.emit typed.request header (m.externals.toList.map fun e => ⟨e.owner, e.path, e.name⟩) with
      | .error d => return failureJson d
      | .ok ⟨_, library⟩ =>
        return program ⟨library.symbols, library.primitives⟩ fun response =>
          response.setObjVal! "llvm" (((response.getObjVal? "llvm").toOption.getD .null).setObjVal! "callees" library.text)
    | none =>
      match LLVM.Emission.emit typed.request header requireExecutable with
      | .error d => return failureJson d
      | .ok artifact => return acknowledge (responseOf artifact)
  | .llvm header requireExecutable true, typed, _ => Id.run do
    if let .tokens .. := typed.source then
      if let .error d := ResourceSource.Wire.dependencySource typed then return failureJson d
    match LLVM.Emission.emit typed.request header requireExecutable with
    | .error d => return failureJson d
    | .ok artifact =>
      let some fields := ResourceSource.FunctionRevision.derivedFields? artifact.revision
        | return failureJson {code := "E_PROTOCOL", message := "invalid LLVM artifact revision"}
      return (responseOf artifact).setObjVal! "function_revision" fields
  | .midir header, typed, _ => Id.run do
    -- The dumps of the modules behind the checked preview output. Each one
    -- reads back as the same module; neither carries acceptance authority.
    match LLVM.Emission.emit typed.request header false with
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
  | .census, typed, _ => Id.run do
    -- The constructors of a checked input whatever the LLVM preview
    -- decides (`LLVM.Census.checked`): an observation for the rejected
    -- rows of the coverage ledger, with no acceptance authority.
    match LLVM.Census.checked typed.request MidIR.Dump.maxBytes with
    | none => return failureJson {code := "E_LIMIT", message :=
        s!"the constructor census exceeds its {MidIR.Dump.maxBytes}-byte bound"}
    | some origins =>
      return acknowledge <| successJson.setObjVal! "census"
        (Lean.Json.mkObj [("origins", Lean.toJson origins)])

/-- The path that the text `bytes` begins with, as its names joined by `::`.
An import item begins with `use`, after `pub` when it is public. -/
private def pathAt (bytes : ByteArray) : String := Id.run do
  let ident := fun (c : Char) => c.isAlphanum || c == '_'
  let blank := fun (cs : List Char) => cs.dropWhile Char.isWhitespace
  let mut cs := bytes.toList.map fun b => Char.ofNat b.toNat
  for word in ["pub".toList, "use".toList] do
    if cs.take word.length == word && !((cs.drop word.length).head?.map ident).getD false then
      cs := blank (cs.drop word.length)
  let mut names : Array String := #[]
  for _ in [:64] do
    let name := cs.takeWhile ident
    if name.isEmpty then break
    names := names.push (String.ofList name)
    cs := blank (cs.drop name.length)
    unless cs.take 2 == [':', ':'] do break
    cs := blank (cs.drop 2)
  return "::".intercalate names.toList

/-- Tell what the two checkers of a program with tokens mean for a diagnostic.

An error in a function that left the table of its module gets the note that
tells why the token replay reads the function.

A function that the ordinary checker reads cannot name a function or a macro
that the token replay reads: the ordinary checker does not know it. When the
path at the place of its diagnostic leads to such a declaration, add the
place of the declaration. The index of the modules with macros or IO follows
the path from the module of the diagnostic, with its rules of visibility, so
the note names only a declaration that the path means, and the diagnostic
stays the one of the ordinary checker. A private declaration is the error
of that index. -/
private def explain (json : Lean.Json) (d : Diagnostic) : Diagnostic := Id.run do
  unless (json.getObjVal? "effects").isOk do return d
  let .ok input := ResourceSource.Wire.surface json | return d
  -- An error in a function that left the table of its module tells why the
  -- token replay reads the function.
  let d := match input.moved.find? fun (start, stop, _) => start ≤ d.span.start && d.span.start < stop with
    | some (_, _, note) => { d with notes := d.notes ++ [note] }
    | none => d
  unless d.code == "E_NAME" && d.message.startsWith "undefined name '" do return d
  let .ok layout := PhysicalSources.layout json | return d
  let inside := fun (s : Span) => s.start ≤ d.span.start && d.span.start < s.end
  -- The module of the diagnostic: the ordinary module with a declaration or
  -- an import around its place, or the module with tokens whose table holds
  -- the function around it.
  let some src := input.project.sources.find? fun src =>
      (src.ordinary && (src.places.any inside || src.imports.any (inside ·.name.span))) ||
        src.shared.any fun item => item.extent.1 ≤ d.span.start && d.span.start < item.extent.2
    | return d
  let some file := layout.files.find? fun f =>
      f.offset ≤ d.span.start && d.span.start < f.offset + f.text.utf8ByteSize
    | return d
  let start := d.span.start - file.offset
  let text := pathAt (file.text.toUTF8.extract start (start + 4096))
  if text.isEmpty then return d
  -- The name of the diagnostic is a name of the path at its place. A name of
  -- a quote has the place of its macro call, and the path there is the macro.
  let missing := (((d.message.drop "undefined name '".length).copy).splitOn "'").headD ""
  unless (text.splitOn "::").contains missing do return d
  let .ok index := Effects.Index.build input.project | return d
  let target ← match index.resolve { text, span := d.span, scope := src.scope } with
    | .ok target => pure target
    -- A private declaration that the token replay reads exists, and the
    -- ordinary checker does not know it.
    | .error e => return if e.code == "E_VISIBILITY" then e else d
  let place : Option (Effects.Tok × String) := match target with
    | .function i => index.functions[i]?.bind fun (f : Effects.Function) =>
      if f.external then none else some (f.name, "a function with macros or IO")
    | .macros ds => ds[0]?.map fun (m : Effects.Macro.Decl) => (m.name, "a macro")
    | _ => none
  let some (name, kind) := place | return d
  return { d with notes := d.notes ++ [⟨s!"`{name.text}` is {kind}, " ++
    "and a module without macros and IO cannot name it", name.span⟩] }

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
    match checked : ResourceSource.Wire.typeCheck json mode.goal with
    | .error d => return failureJson (explain json d)
    | .ok typed => return answer json acknowledge mode typed checked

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
