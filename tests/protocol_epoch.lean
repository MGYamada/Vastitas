import tests.common

/-! The single wire schema epoch (#533, #521). The frontend writes only
its `protocol`, the kernel accepts only its `currentProtocol`, and
`--version` reports that one number. Every other version fails closed by
its version alone with the matching-binaries `E_PROTOCOL`: the retired
protocols 2 to 9 in the shape they had, and in the shape of the current
envelope, and the never-public 0, 1 and the next number. Nothing falls back
to an older decoder. Within the epoch, the names that only old envelopes
had are unknown fields: the top-level `input`, a flat module, and the
spelling `dimension` of the `dim` op, capability and `geometry_compat` slot. -/
namespace Vastitas.Test.ProtocolEpoch

open Lean (Json toJson)
open System (FilePath)

def PROGRAM : String := "fn main() -> Int { 42 }"

/-- The frontend's request of a package with indexed declarations, a
`geometry_compat` export and the `dim` op and capability: the
`geometry-compat` example with its standard library. -/
def geometryRequest : IO Json := do
  capturedWire
      (← manifestCommand "check"
          ((← root) / "examples/packages/geometry/geometry-compat/Vastitas.toml")) currentProtocol

/-- The kernel's answer to `request` at `version`, in `mode`: `E_PROTOCOL` with
the matching-binaries message, the request's own version and no source. -/
def assertFailsByVersion (request : Json) (version : Nat) (mode : String) : IO Unit := do
  let response ← kernel request mode
  assertWireRejected response "E_PROTOCOL"
  expect! response["diagnostics"][0]["message"] == otherProtocolMessage version,
    s!"{response.compress}"
  expect! response["version"] == version, s!"{response.compress}"
  expect! (← response["diagnostics"].items).size == 1, s!"{response.compress}"

@[test] def the_frontend_the_kernel_and_version_share_one_epoch : IO Unit := do
  expect! currentProtocol == (← kernelProtocol)
  let output ← (← cli).arg "--version" |>.output
  expect! output.success
  expect! (← utf8 output.stdout).trimmed ==
      s!"vastitas {← packageVersion} (wire protocol {(← kernelProtocol)})"
  for raw in #[(← request PROGRAM "epoch.vast"), (← geometryRequest)] do
    expect! raw["version"] == (← kernelProtocol)
    expect! (raw.get? "input").isNone, s!"{raw.compress}"
    for mode in #["check", "check-entry"] do
      let response ← kernel raw mode
      expect! response["ok"] == true, s!"{response.compress}"
      expect! response["version"] == (← kernelProtocol), s!"{response.compress}"
    let nine ← Place.of raw
    nine["version"].set (json% 9)
    assertFailsByVersion (← nine.get) 9 "check"

@[test] def implicit_package_roots_match_the_first_physical_token_or_eof : IO Unit := do
  let s ← Scratch.empty "implicit module roots"
  let prefix' := "// 名\r\n\u2003 "
  let empty := "// café\r\n\u00a0\t"
  s.writePackage "empty" empty ""
  s.writePackage "other" "pub fn value() -> Int { 7 }" ""
  s.writePackage "app" s!"{prefix'}{PROGRAM}" "one={path='../empty'}\ntwo={path='../other'}"
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  let fileOffset := fun (name : String) => do
    let label := s!"{name}@0.1.0/main.vast"
    (← ((← raw["root_source"]["files"].items).find?
        (fun (f : Json) => f["path"] == label)).must)["offset"].nat
  let rootPointer := fun (name : String) => do
    let packages ← raw["packages"].items
    let p ← (packages.findIdx? (fun (p : Json) => p["name"] == name)).must
    let m ← ((← (← packages[p]?.must)["modules"].items).findIdx?
        (fun (m : Json) => m["path"] == json% [])).must
    return s!"/packages/{p}/modules/{m}"
  let app ← rootPointer "app"
  let dep ← rootPointer "empty"
  let first := (← fileOffset "app") + prefix'.utf8ByteSize
  let eof := (← fileOffset "empty") + empty.utf8ByteSize
  let appSpan := json% {"start": $(first), "end": $(first + 2), "line": 2, "column": 3}
  let eofSpan := json% {"start": $(eof), "end": $(eof), "line": 2, "column": 3}
  expect! (← raw.pointer app)["span"] == appSpan
  expect! (← raw.pointer dep)["span"] == eofSpan
  let triple := "aarch64-apple-darwin"
  let layout := "e-m:o-i64:64-n32:64-S128"
  let accepted ← kernelWithArgs raw #["llvm-check", triple, layout]
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  for (field, value) in #[
    ("span/start", toJson (first + 1)),
    ("span/end", toJson first),
    ("span/line", json% 1),
    ("span/column", json% 4),
    ("public", json% false)] do
    let changed ← Place.of raw
    (← changed.pointer s!"{app}/{field}").set value
    let response ← kernel (← changed.get) "check"
    assertWireRejected response "E_MODULE_SOURCE"
    expect! response["diagnostics"][0]["span"] == appSpan
  -- Both dependencies are unused. A different dependency's genuine span
  -- cannot stand in for the EOF token of the empty package.
  let changed ← Place.of raw
  (← changed.pointer dep)["span"].set (← raw.pointer (← rootPointer "other"))["span"]
  for route in #[
    #["check"],
    #["check-entry"],
    #["function-revision"],
    #["llvm-check", triple, layout],
    #["llvm-build", triple, layout]] do
    let response ← kernelWithArgs (← changed.get) route
    assertWireRejected response "E_MODULE_SOURCE"
    expect! response["diagnostics"][0]["span"] == eofSpan
    expect! (response.get? "llvm").isNone && (response.get? "function_revision").isNone

@[test] def flat_and_library_inputs_share_the_synthetic_module_origin : IO Unit := do
  let s ← Scratch.empty "flat module origin"
  let prefix' := "// λ\r\n  "
  discard <| s.write "main.vast" s!"{prefix'}{PROGRAM}"
  discard <| s.write "lib.vast" "fn unused() -> Int { 19 }"
  for files in #[#["main.vast"], #["main.vast", "--lib", "lib.vast"]] do
    let raw ← capturedWire ((← s.cli).arg "check" |>.args files) currentProtocol
    let module := raw["packages"][0]["modules"][0]
    expect! module["span"] == json% {"start": 0, "end": 0, "line": 1, "column": 1}
    expect! (← kernel raw "function-revision")["ok"] == true
    for (lo, hi, line, column) in #[
      (prefix'.utf8ByteSize, prefix'.utf8ByteSize + 2, 2, 3),
      (0, 0, 2, 1),
      (0, 0, 1, 3)] do
      let moved ← Place.of raw
      moved["packages"][0]["modules"][0]["span"].set
          (json% {"start": $(lo), "end": $(hi), "line": $(line), "column": $(column)})
      assertWireRejected (← kernel (← moved.get) "function-revision") "E_PROTOCOL"

@[test] def root_source_is_the_physical_package_entry_at_its_global_byte_offset : IO Unit := do
  let s ← Scratch.empty "root source"
  let entry := "// λ\r\nmod inner {} mod external; fn main() -> Int { dep::answer() }"
  s.writePackage "dep" "pub fn answer() -> Int { 42 }" ""
  s.writePackage "app" entry "dep={path='../dep'}"
  discard <| s.write "app/external.vast" "pub fn answer() -> Int { 13 }"
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  let start :=
      (← #["app/Vastitas.toml", "dep/Vastitas.toml", "dep/main.vast"].mapM
          (fun (path : String) => do
            return (← FilePath.metadata (s.path / path)).byteSize.toNat + 1)).sum
  let root := raw["root_source"]
  expect! root["offset"] == start
  expect! root["text"] == entry
  let paths :=
      #[
        "app/Vastitas.toml",
        "dep/Vastitas.toml",
        "dep/main.vast",
        "app/main.vast",
        "app/external.vast"]
  let mut next : Nat := 0
  let files ← root["files"].items
  expect! files.size == paths.size
  for (file, path) in files.zip paths do
    -- The request names each file by its package's label and its path in
    -- the package (#1046).
    let text ← read (s.path / path)
    let (package, relative) ← (path.splitOnce? "/").must
    expect! file["path"] == s!"{package}@0.1.0/{relative}"
    expect! file["offset"] == next
    if path == "app/main.vast" then
      expect! (file.get? "text").isNone
    else
      expect! file["text"] == text
    next := next + (text.utf8ByteSize + 1)
  expect! (← kernel raw "check")["ok"] == true
  for mode in #["check", "function-revision"] do
    let missing ← Place.of raw
    discard <| missing["root_source"].erase "files"
    assertWireRejected (← kernel (← missing.get) mode) "E_PROTOCOL"
    let gap ← Place.of raw
    gap["root_source"]["files"][1]["offset"].set (json% 1)
    assertWireRejected (← kernel (← gap.get) mode) "E_PROTOCOL"
    let duplicate ← Place.of raw
    duplicate["root_source"]["files"][3]["text"].set (toJson entry)
    assertWireRejected (← kernel (← duplicate.get) mode) "E_PROTOCOL"
    -- Length-first manifest lookup must distinguish equal-length names.
    let foreign ← Place.of raw
    foreign["root_source"]["files"][1]["path"].set
        (toJson ((← raw["root"].text).replace "app@" "xyz@"))
    let response ← kernel (← foreign.get) mode
    assertWireRejected response "E_PROTOCOL"
    expect! (← response["diagnostics"][0]["message"].text).contains
        "physical inputs omit a package manifest"
    let renamed ← Place.of raw
    renamed["file"].set (json% "unrelated.vast")
    assertWireRejected (← kernel (← renamed.get) mode) "E_PROTOCOL"
    for index in #[1, 2, 3] do
      let repeated ← Place.of raw
      repeated["root_source"]["files"][index]["path"].set raw["root"]
      assertWireRejected (← kernel (← repeated.get) mode) "E_PROTOCOL"
    let outside ← Place.of raw
    let app ← (← (← outside["packages"].items).findM?
        (fun p => do return (← p["source"].get) == raw["root"])).must
    let module ← (← (← app["modules"].items).findM?
        (fun m => do return (← m["path"].get) == json% [])).must
    module["span"]["end"].set (toJson (start + entry.utf8ByteSize + 1))
    assertWireRejected (← kernel (← outside.get) mode) "E_PROTOCOL"
    -- Keep every physical record and byte in place, but mark the
    -- dependency source as the entry instead of the root module.
    let wrongEntry ← Place.of raw
    let closure := wrongEntry["root_source"]
    closure["files"][3]["text"].set (toJson entry)
    closure["offset"].set (← closure["files"][2]["offset"].get)
    closure["text"].set (← (← closure["files"][2].erase "text").must)
    assertWireRejected (← kernel (← wrongEntry.get) mode) "E_PROTOCOL"

@[test] def physical_manifest_editions_bind_the_root_and_unused_dependencies : IO Unit := do
  let s ← Scratch.empty "physical manifest edition"
  s.writePackage "dep" "pub fn answer() -> Int { 9 }" ""
  s.writePackage "app" PROGRAM "dep={path='../dep'}"
  let raw ← s.captured "app/Vastitas.toml" currentProtocol
  let target := #["llvm-check", "aarch64-apple-darwin", "e-m:o-i64:64-n32:64-S128"]
  let build := #["llvm-build", (← target[1]?.must), (← target[2]?.must)]
  let routes := #[#["check"], #["check-entry"], #["function-revision"], target, build]
  for args in routes do
    let result ← kernelWithArgs raw args
    expect! result["ok"] == true, s!"{result.compress}"
  -- All following spans stay fixed because each edit preserves the byte count.
  for row in #[0, 1] do
    for (old, new) in #[
      ("2026", "2025"),
      ("edition =", "missing ="),
      ("\"2026\"", "2026  "),
      ("root='main.vast'", "#oot='main.vast'")] do
      let changed ← Place.of raw
      let text := changed["root_source"]["files"][row]["text"]
      text.set (← checkedReplace (← (← text.get).text) old new)
      for args in routes do
        let result ← kernelWithArgs (← changed.get) args
        assertWireRejected result "E_PROTOCOL"
        expect! (← result["diagnostics"][0]["message"].text).contains "package.edition"
        expect! (result.get? "llvm").isNone && (result.get? "function_revision").isNone
  let detached ← Place.of raw
  detached["file"].set (json% "main.vast")
  detached["root_source"].set (json% {"offset": 0, "text": $(PROGRAM)})
  assertWireRejected (← kernel (← detached.get) "check") "E_PROTOCOL"

@[test] def manifest_table_ownership_is_checked_before_revision_or_llvm_output : IO Unit := do
  let s ← Scratch.empty "manifest table ownership"
  s.writePackage "dep" "pub indexed marker Spare;" ""
  discard <| s.write "app/main.vast" (← read "llvm/fixtures/AssembledBool.vast")
  let manifest := "app/Vastitas.toml"
  let package := "[package]\nname='app'\nversion='0.1.0'\nedition='2026'\nroot='main.vast'"
  let metadata := "name='app',version='0.1.0',edition='2026'"
  let dep := "[dependencies.dep]\npath='../dep'"
  -- Keep every source offset outside this manifest fixed across the mutations.
  let padded := fun (doc : String) => s!"{doc.wide 256}\n"
  let target := llvmCheck
  let mut firstRevision := none
  for valid in #[
    s!"{dep}\n[dependencies]\n{package}",
    s!"package=\{{metadata},root='main.vast'}\ndependencies=\{dep.path='../dep'}",
    s!"dependencies.dep.path='../dep'\n{package}"] do
    discard <| s.write manifest (padded valid)
    let output ← (← s.command "check" manifest).args
            #[
              "--llvm-preview",
              "--target-triple",
              (← target[1]?.must),
              "--data-layout",
              (← target[2]?.must)]
        |>.output
    success output
    expect! output.stdout == (← IO.FS.readBinFile "llvm/src/assembled-bool.ll")
    let raw ← Place.of (← s.captured manifest currentProtocol)
    if let some revision := firstRevision then
      raw["expected_function_revision"].set revision
      assertWireRejected (← kernelWithArgs (← raw.get) target) "E_FUNCTION_REVISION"
    else
      let response ← kernelWithArgs (← raw.get) #["function-revision"]
      expect! response["ok"] == true, s!"{response.compress}"
      firstRevision := some response["function_revision"]
  let raw ← s.captured manifest currentProtocol
  for invalid in #[
    s!"{package}\n['package']\n{dep}",
    s!"package.name='app'\n[package]\nversion='0.1.0'\nedition='2026'\nroot='main.vast'\n{dep}",
    s!"package=\{{metadata}}\npackage.root='main.vast'\n{dep}",
    s!"package.root='main.vast'\npackage=\{{metadata}}\n{dep}",
    s!"{dep}\n[dependencies.\"dep\"]\n{package}",
    s!"dependencies=\{}\n{dep}\n{package}",
    s!"dependencies=\{dep=\{},dep.path='../dep'}\n{package}"] do
    let doc := padded invalid
    discard <| s.write manifest doc
    discard <| expectCode (← s.checkManifest manifest) "E_MANIFEST"
    let changed ← Place.of raw
    let original := changed["root_source"]["files"][0]["text"]
    expect! (← (← original.get).text).utf8ByteSize == doc.utf8ByteSize
    original.set (toJson doc)
    for args in #[
      #["check"],
      #["check-entry"],
      #["function-revision"],
      target,
      #["llvm-build", (← target[1]?.must), (← target[2]?.must)]] do
      let response ← kernelWithArgs (← changed.get) args
      assertWireRejected response "E_PROTOCOL"
      expect! (response.get? "function_revision").isNone && (response.get? "llvm").isNone

@[test] def physical_edition_accepts_equivalent_toml_and_ignores_decoys : IO Unit := do
  let s ← Scratch.empty "manifest edition syntax"
  discard <| s.write "app/main.vast" PROGRAM
  -- A package name holds no decoy (#1046), so the root carries the decoy key
  -- and table header, in a multi-line string whose line ends are escaped.
  discard <| s.write "app/edition = \"2025\"[other]main.vast" PROGRAM
  let manifest := "app/Vastitas.toml"
  for doc in #[
    "[package]\nedition='2026'\nname='app'\nversion='0.1.0'\nroot='main.vast'",
    "package={ edition='2026', name='app', version='0.1.0', root='main.vast' }",
    "package.\"ed\\u0069tion\"=\"20\\u00326\"\r\npackage.name='app'\r\npackage.version='0.1.0'\r\npackage.root='main.vast'",
    "[package]\nname='app'\nversion='0.1.0'\nroot=\"\"\"\\\nedition = \"2025\"\\\n[other]main.vast\"\"\"\nedition=\"\"\"\n20\\\n 26\"\"\" # edition = '2025'"] do
    discard <| s.write manifest doc
    success (← s.checkManifest manifest)
  let doc :=
      "[package]\n#dition='2026'\n#oot='alias'\nedition='2026'\nname='app'\nversion='0.1.0'\nroot='main.vast'"
  discard <| s.write manifest doc
  let raw ← s.captured manifest currentProtocol
  for (old, new) in #[
    ("#dition", "edition"),
    ("\nedition='2026'", "\nedition='2025'"),
    ("#oot='alias'", "root='alias'"),
    ("#oot='alias'", "typo='alias'"),
    ("root='main.vast'", "root=''         ")] do
    expect! old.utf8ByteSize == new.utf8ByteSize
    let changed ← Place.of raw
    changed["root_source"]["files"][0]["text"].set (← checkedReplace doc old new)
    assertWireRejected (← kernel (← changed.get) "check") "E_PROTOCOL"

@[test] def every_package_carries_the_edition_including_flat_library_inputs : IO Unit := do
  let s ← Scratch.empty "flat edition"
  let entry := "fn main() -> Int { answer() }"
  discard <| s.write "main.vast" entry
  discard <| s.write "library.vast" "fn answer() -> Int { 42 }"
  let withLibrary ← capturedWire ((← s.cli).args #["check", "main.vast", "--lib", "library.vast"])
      currentProtocol
  expect! withLibrary["root"] == "vastitas:compat:flat"
  expect! withLibrary["root_source"] ==
      json% {"offset": 0,
       "text": $(entry),
       "files": [{"offset": 0, "path": "main.vast"},
        {"offset": $(entry.utf8ByteSize + 1),
         "path": "library.vast",
         "text": "fn answer() -> Int { 42 }"}]}
  -- APFS cannot create arbitrary Unix paths. Submit byte paths directly
  -- to the real kernel on both hosts and check the enclosing revision.
  let bytePath ← Place.of withLibrary
  bytePath["root_source"]["files"][1]["path"].set (json% [108, 255])
  let receipt ← kernel (← bytePath.get) "function-revision"
  expect! receipt["ok"] == true, s!"{receipt.compress}"
  bytePath["expected_function_revision"].set receipt["function_revision"]
  expect! (← kernel (← bytePath.get) "check")["ok"] == true
  bytePath["root_source"]["files"][1]["path"].set (json% [108, 254])
  assertWireRejected (← kernel (← bytePath.get) "check") "E_FUNCTION_REVISION"
  for bad in #[json% [], json% [108], json% [0, 255], json% [256]] do
    bytePath["root_source"]["files"][1]["path"].set bad
    assertWireRejected (← kernel (← bytePath.get) "check") "E_PROTOCOL"
  for raw in #[(← request PROGRAM "edition.vast"), withLibrary, (← geometryRequest)] do
    let packages ← raw["packages"].items
    expect! !packages.isEmpty
    for package in packages do
      expect! package["edition"] == "2026"
    for mode in #["check", "check-entry"] do
      expect! (← kernel raw mode)["ok"] == true
    -- Bypass Rust and tamper each package independently, including every
    -- dependency and the protected flat identity. Neither kernel mode may
    -- accept a missing edition or normalize another JSON spelling of it.
    for i in [0:packages.size] do
      for edition in #[
        none,
        some (json% "2025"),
        some (json% "2027"),
        some (json% "2026 "),
        some (json% 2026),
        some (json% true),
        some Json.null,
        some (json% ["2026"]),
        some (json% {"value": "2026"})] do
        let invalid ← Place.of raw
        let package := invalid["packages"][i]
        match edition with
        | some value => package["edition"].set value
        | none => discard <| package.erase "edition"
        for mode in #["check", "check-entry"] do
          let response ← kernel (← invalid.get) mode
          assertWireRejected response "E_PROTOCOL"
          expect! (← response["diagnostics"][0]["message"].text).contains "edition",
            s!"{response.compress}"

/-- The request at `version` in the shape that protocol had, for the flat
unit of `flat` and for the package request `package` of the same
program: the flat module of 2 and 4, the package request without `input`
of 3, and with `"input": "package"` of 4 to 9. -/
def retiredShapes (version : Nat) (flat : Json) (package : Json) : IO (Array Json) := do
  let module ← Place.of (← (flatModule (← Place.of flat)).take)
  let mut shapes : Array Json := #[]
  if version == 2 || version == 4 then
    for record in #["functions", "generics", "abstract_types"] do
      if (← module[record].get).isArray then
        for item in ← module[record].items do discard <| item.erase "public"
    let old ← Place.of (json% {"version": $(version),
     "file": $(flat["file"]),
     "functions": $((← module["functions"].get)),
     "generics": $((← module["generics"].get)),
     "methods": $((← module["methods"].get))})
    if version == 4 then
      old["input"].set (json% "flat")
    shapes := shapes.push (← old.get)
  if 3 ≤ version && version ≤ 9 then
    let old ← Place.of package
    old["version"].set (toJson version)
    discard <| old.erase "legacy_geometry"
    if version >= 4 then
      old["input"].set (json% "package")
    shapes := shapes.push (← old.get)
  return shapes

/-- Every shape of the request at `version`, in `check` and in `emit`, fails
closed by its version alone: the request of the epoch relabelled, and for 2
to 9 the shape that the version had. -/
def failsClosed (version : Nat) : IO Unit := do
  let flat ← request PROGRAM "epoch.vast"
  let package ← geometryRequest
  let relabelled := #[flat, package].map (·.setObjVal! "version" (toJson version))
  for shape in relabelled ++ (← retiredShapes version flat package) do
    for mode in #["check", "check-entry"] do
      assertFailsByVersion shape version mode

/-- The retired protocols and the numbers that were never public: every
version below the epoch, so that a later epoch tests this one as retired. -/
@[test] def every_version_below_the_epoch_fails_closed : IO Unit := do
  let versions := Array.range currentProtocol
  expect! versions.size >= 10 && versions.contains 9, s!"{repr versions}"
  for version in versions do
    failsClosed version

@[test] def the_next_protocol_fails_closed : IO Unit := do
  failsClosed (currentProtocol + 1)

/-- A kernel of another epoch answers a request of this one with the
matching-binaries `E_PROTOCOL` at the request's version; the CLI shows that
diagnostic and fails. -/
@[test] def a_kernel_of_another_epoch_is_reported_as_a_mismatched_build : IO Unit := do
  let scratch ← Scratch.empty "epoch mismatch"
  discard <| scratch.write "main.vast" PROGRAM
  let message :=
      s!"IR protocol version {currentProtocol} is not protocol {currentProtocol +
          1} of this kernel; \
         the compiler and the kernel must come from the same Vastitas build: rebuild them together"
  let answer :=
      json% {"version": $(currentProtocol),
       "ok": false,
       "diagnostics": [{"code": "E_PROTOCOL", "message": $(message)}]}
  let backend ← scratch.write "kernel"
      s!"#!/bin/sh\ncat >/dev/null\nprintf '%s\\n' '{answer.compress}'\nexit 1\n"
  chmod backend "755"
  let output ← (← scratch.cli).env "VASTITAS_KERNEL" backend
      |>.args #["check", "main.vast"]
      |>.output
  expect! !output.success
  let stderr := output.err
  expect! stderr.contains s!"E_PROTOCOL: {message}", stderr

@[test] def a_protocol_nine_envelope_relabelled_as_the_epoch_keeps_input_unknown : IO Unit := do
  for raw in #[(← request PROGRAM "epoch.vast"), (← geometryRequest)] do
    let raw := raw.setObjVal! "input" (json% "package")
    for mode in #["check", "check-entry"] do
      let response ← kernel raw mode
      assertWireRejected response "E_PROTOCOL"
      expect! response["diagnostics"][0]["message"] == "unknown protocol field 'input'"
      expect! response["version"] == currentProtocol

@[test] def a_flat_module_labelled_as_the_epoch_is_rejected : IO Unit := do
  let raw ← Place.of (← request PROGRAM "epoch.vast")
  let module ← (flatModule raw).take
  let flat :=
      json% {"version": $(currentProtocol),
       "file": "epoch.vast",
       "functions": $(module["functions"]),
       "generics": $(module["generics"]),
       "methods": $(module["methods"])}
  for mode in #["check", "check-entry"] do
    let response ← kernel flat mode
    assertWireRejected response "E_PROTOCOL"
    expect! response["diagnostics"][0]["message"] == "unknown protocol field 'functions'"
  let both ← Place.of (← request PROGRAM "epoch.vast")
  both["functions"].set module["functions"]
  assertWireRejected (← kernel (← both.get) "check") "E_PROTOCOL"

/-- Applies `edit` at every place of `value`, recursively, and counts the
places where it applied. -/
partial def rewrite (value : Place) (edit : Place → IO Bool) : IO Nat := do
  let mut count := (← edit value).toNat
  for part in ← value.parts do count := count + (← rewrite part edit)
  return count

/-- A copy of `value` with `edit` applied at every place; at least one applies. -/
def rewriteCopy (value : Json) (edit : Place → IO Bool) : IO Json := do
  let copy ← Place.of value
  expect! (← rewrite copy edit) > 0
  copy.get

/-- A copy of `value` with `edit` applied to the entries of every
`capabilities` list. -/
def rewriteCapabilities (value : Json) (edit : Place → IO Bool) : IO Json := do
  rewriteCopy value fun place => do
    let list := place["capabilities"]
    unless (← list.get).isArray do return false
    let mut found := false
    for entry in ← list.items do
      if ← edit entry then found := true
    return found

/-- A copy of `value` with `edit` applied to the settings of every
`geometry_compat` export. -/
def rewriteGeometry (value : Json) (edit : Place → IO Bool) : IO Json := do
  rewriteCopy value fun place => do
    let profile := place["geometry_compat"]
    unless (← profile.get).isObject do return false
    let scheme ← edit profile["scheme"]
    return (← edit profile["smooth"]) || scheme

/-- The wire spells the op, the capability and the `geometry_compat` slot of
`dim(…)` as `dim`; the spelling `dimension` in each of these places is
rejected. -/
@[test] def the_dimension_spelling_of_dim_is_rejected : IO Unit := do
  let original ← geometryRequest
  let text := original.compress
  expect! text.contains r#""op":"dim""#, text
  expect! text.contains r#""capabilities":["origin","dim"]"#, text
  let op := fun (value : Place) => do
    let found := (← value.get).get? "op" == some (json% "dim")
    if found then
      value["op"].set (json% "dimension")
    return found
  let capability := fun (value : Place) => do
    let found := (← value.get) == json% "dim"
    if found then
      value.set (json% "dimension")
    return found
  let slot := fun (value : Place) => do
    let some entry ← value.erase "dim" | return false
    value["dimension"].set entry
    return true
  for (label, edited, message) in #[
    ("op", (← rewriteCopy original op), "unknown indexed primitive contract"),
    ("capability",
     (← rewriteCapabilities original capability),
     "unsupported implementation capability"),
    ("geometry_compat slot",
     (← rewriteGeometry original slot),
     "unknown protocol field 'dimension'")] do
    let response ← kernel edited "check"
    assertWireRejected response "E_PROTOCOL"
    expect! response["diagnostics"][0]["message"] == message, s!"{label}: {response.compress}"

@[test] def each_physical_dependency_alias_belongs_to_the_manifest_that_declares_it : IO Unit := do
  let s ← Scratch.empty "manifest dependency declarations"
  s.writePackage "dep" "pub fn answer() -> Int { 9 }" ""
  s.writePackage "app" PROGRAM "alpha={path='../dep'}\nomega={path='../linked'}"
  symlink (s.path / "dep") (s.path / "linked")
  let root := "app/Vastitas.toml"
  let raw ← s.captured root currentProtocol
  let triple := "aarch64-apple-darwin"
  let layout := "e-m:o-i64:64-n32:64-S128"
  let accepted ← kernelWithArgs raw #["llvm-check", triple, layout]
  expect! accepted["ok"] == true, s!"{accepted.compress}"
  let stale ← Place.of raw
  let row := stale["root_source"]["files"][0]
  let offset ← (← row["offset"].get).nat
  let text ← checkedReplace (← (← row["text"].get).text) "omega=" "theta="
  let start ← (text.offset? "theta=").must
  row["text"].set (toJson text)
  for route in #[
    #["check"],
    #["check-entry"],
    #["function-revision"],
    #["llvm-check", triple, layout],
    #["llvm-build", triple, layout]] do
    let response ← kernelWithArgs (← stale.get) route
    assertWireRejected response "E_MANIFEST_SOURCE"
    let diagnostic := response["diagnostics"][0]
    expect! diagnostic["span"]["start"] == toJson (offset + start)
    expect! diagnostic["span"]["end"] == toJson (offset + start + "theta".utf8ByteSize)
    expect! (← diagnostic["message"].text).contains "theta"
    expect! (response.get? "llvm").isNone && (response.get? "function_revision").isNone
  -- The two written aliases can legitimately point to one canonical package.
  -- Equivalent dotted, quoted and table syntax preserves the same LLVM bytes.
  let path := s.path / root
  let manifest ← read path
  let start ← (manifest.offset? "[dependencies]").must
  let alternate :=
      s!"dependencies.\"o\\u006dega\".path='../linked'\n{manifest.cut 0
          start}[dependencies.alpha]\npath='../dep'\n"
  discard <| s.write root alternate
  let reordered ← s.captured root currentProtocol
  expect! (← kernelWithArgs reordered #["llvm-check", triple, layout])["llvm"] == accepted["llvm"]

@[test] def legacy_geometry_exports_replay_the_physical_manifest_roles_and_presence : IO Unit := do
  let raw ← geometryRequest
  expect! (← kernel raw "check")["ok"] == true
  let old := "identity = \"self::scheme::id\""
  for (from', to, written) in #[
    (old, "identity = \"self::smooth::id\"", "\"self::smooth::id\""),
    ("point = \"self::Point\"", "point = \"self::Other\"", "\"self::Other\""),
    ("dimension = \"self::scheme::dim\"",
     "dimension = \"self::smooth::dim\"",
     "\"self::smooth::dim\"")] do
    let changed ← Place.of raw
    let row ← (← (← changed["root_source"]["files"].items).findM?
        (fun f => do return (← f["text"].get).text?.any (·.contains old))).must
    let offset ← (← row["offset"].get).nat
    let source ← (← row["text"].get).text
    let start := (← (source.offset? from').must) + (← (to.offset? written).must)
    let source := source.replaceFirst from' to
    row["text"].set (toJson source)
    let response ← kernel (← changed.get) "check"
    assertWireRejected response "E_MANIFEST_SOURCE"
    let span := response["diagnostics"][0]["span"]
    expect! span["start"] == toJson (offset + start)
    expect! span["end"] == toJson (offset + start + written.utf8ByteSize)
    expect! span["line"] == (source.cut 0 start).textLines.size
  let missing ← Place.of raw
  let row ← (← (← missing["root_source"]["files"].items).findM?
      (fun f => do return (← f["text"].get).text?.any (·.contains old))).must
  let source ← (← row["text"].get).text
  let start ← (source.offset? "[geometry_compat]").must
  let absent := s!"{source.cut 0 start}{" ".times (source.utf8ByteSize - start)}"
  row["text"].set (toJson absent)
  let response ← kernel (← missing.get) "function-revision"
  assertWireRejected response "E_MANIFEST_SOURCE"
  expect! (response.get? "function_revision").isNone

end Vastitas.Test.ProtocolEpoch
