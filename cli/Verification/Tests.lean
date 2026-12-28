import cli.Verification

/-! Tests of the pure parts of the verification stages. The Rust driver tests
run the workers and the whole audit with substitute tools. -/
namespace Vastitas.Host.Verification.Tests

-- SHA-256: the examples of FIPS 180-4, and every split of a message at the
-- length where the padding needs one more block.
#guard Sha256.digest .empty ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.digest "abc".toUTF8 ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Sha256.digest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard Sha256.digest (ByteArray.mk (Array.replicate 1000 97)) ==
  "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
#guard (List.range 57).all fun n =>
  let message := "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8
  (((({} : Sha256.State).update (message.extract 0 n)).update (message.extract n 56)).finish ==
    Sha256.digest message)

-- JSON. A value is rendered as it was read, except for its spaces, its escapes
-- and the order of its fields.
private def reads (text : String) (shown : String := text) : Bool :=
  match Json.parse text with
  | .ok j => j.render == shown
  | .error _ => false

private def rejects (text reason : String) : Bool :=
  match Json.parse text with
  | .ok _ => false
  | .error e => e == reason

#guard ["null", "true", "false", "0", "42", "-7", "-0", "1.50", "1e9", "2E-3", "0.0", "\"\"", "[]", "{}",
  "[1,[2],{\"a\":[]}]", "{\"a\":1,\"b\":2}", "\"«é𝄞»\"",
  "123456789012345678901234567890"].all reads
#guard reads " { \"a\" :\t[ 1 ,\r\n2 ] } " "{\"a\":[1,2]}"
#guard reads r#""\u0041\"\\\/\b\f\n\r\t\ud834\udd1e""# "\"A\\\"\\\\/\\b\\f\\n\\r\\t𝄞\""
#guard reads "[0,{\"b\":{\"z\":0,\"é\":1,\"Z\":2},\"a\":[]}]" "[0,{\"a\":[],\"b\":{\"Z\":2,\"z\":0,\"é\":1}}]"
#guard (Json.parse "\"\\u0000\"").toOption == some (.str "\x00")
#guard Json.quote "a\"\\\n\x1f" == r#""a\"\\\n\u001f""#
-- json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",",":")).
#guard (Json.parse r#"{"b":[1,-2,"q\"\\\n\u0001\u007fé"],"a":null,"c":true}"#).toOption.any fun j =>
  j.render == "{\"a\":null,\"b\":[1,-2,\"q\\\"\\\\\\n\\u0001\x7fé\"],\"c\":true}" &&
    Sha256.digest j.render.toUTF8 ==
      "238aed5230de82299c182022316c12b2b9ca3b7dda5717d236b6fe5bbc5126a6"
#guard (Json.parse "{\"b\":[],\"a\":[1,{\"c\":{},\"b\":\"x\"}]}").toOption.any (·.pretty ==
  "{\n  \"a\": [\n    1,\n    {\n      \"b\": \"x\",\n      \"c\": {}\n    }\n  ],\n  \"b\": []\n}")

#guard ["{\"a\":1,\"a\":1}", "[{\"a\":{\"b\":0,\"c\":1,\"b\":0}}]", "{\"a\":1,\"\\u0061\":2}"].all
  (rejects · Json.duplicate)
#guard rejects ("{" ++ String.join ((List.range 40).map fun i => s!"\"k{i}\":0,") ++ "\"k7\":0}")
  Json.duplicate
#guard ["", " ", "{", "[1", "[1,]", "{\"a\":1,}", "{\"a\"}", "{a:1}", "nul", "nulll", "NaN", "Infinity",
  "+1", "01", "-", "1.", ".5", "1e", "1e+", "\"", "\"a", "\"\\", "\"\\x\"", "\"\\u12\"", "\"\n\"", "\"\x00\"",
  "\"\\ud834\"", "\"\\ud834\\u0041\"", "\"\\udd1e\"", "1 2", "[]]", "{} x", "'a'", "[1 2]"].all fun text =>
  match Json.parse text with
  | .ok _ => false
  | .error e => e.startsWith "invalid JSON at byte "
-- Bounds on the depth and on the digits of an integer.
private def nested (n : Nat) : String :=
  String.ofList (List.replicate n '[' ++ ['0'] ++ List.replicate n ']')
#guard reads (nested Json.maxDepth)
#guard rejects (nested (Json.maxDepth + 1))
  s!"invalid JSON at byte {Json.maxDepth + 1}: nesting limit exceeded"
#guard reads (String.ofList (List.replicate Json.maxDigits '9'))
#guard !reads (String.ofList (List.replicate (Json.maxDigits + 1) '9'))
-- A range ends the text, and bytes that are not UTF-8 are rejected.
#guard (Json.parseRange "[1]2".toUTF8 0 3).toOption == some (.arr #[.nat 1])
#guard (Json.parseRange "[1]2".toUTF8 1 2).toOption == some (.nat 1)
#guard (Json.parseRange "\"ab\"".toUTF8 0 3).toOption.isNone
#guard (Json.parseRange ⟨#[34,0xff,34]⟩ 0 3).toOption.isNone
#guard (Json.parseRange ⟨#[34,0xe3,0x80,34]⟩ 0 4).toOption.isNone

-- The identities of the toolchain.
private def versionLine := "Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit " ++
  "eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)\n"
#guard leanIdentity versionLine
#guard !leanIdentity (versionLine.replace "4.35.0" "4.36.0")
#guard !leanIdentity (versionLine.replace "eb6cafb7" "eb6cafb8")
#guard !leanIdentity (versionLine.replace ", Release)" ", Debug)")
#guard ["usage\nnanoda_bin 0.4.19\r\n", "nanoda_bin 0.4.19", "a\u2028nanoda_bin 0.4.19\x0bb"].all
  checkerIdentity
#guard ["nanoda_bin 0.4.190\n", "nanoda_bin 0.4.1\n", " nanoda_bin 0.4.19\n", "",
  "nanoda_bin 0.4.19\x1f"].all (!checkerIdentity ·)
#guard (match Toolchain.configuration "/work/a\"b.ndjson".toUTF8 with
  | some config => match Json.parse (String.fromUTF8! config), Json.parse Toolchain.policyFile with
    | .ok (.obj fields), .ok (.obj policy) =>
      fields == policy.push ("export_file_path", .str "/work/a\"b.ndjson")
    | _, _ => false
  | none => false)
#guard (Toolchain.configuration ⟨#[47,0xff]⟩).isNone

-- The environment and the record of a worker.
private def session (modules : List String) : Session :=
  ⟨.empty, "/opt/lean".toUTF8, (modules.map String.toUTF8).toArray⟩
private def environment (modules : List String) : Option (List String) :=
  (session modules).environment.toOption.map (·.toList.map lossy)
#guard environment ["/a", "/b c"] ==
  some ["LEAN_SYSROOT=/opt/lean", "LEAN_NUM_THREADS=1", "LEAN_PATH=/a:/b c"]
#guard environment [] == some ["LEAN_SYSROOT=/opt/lean", "LEAN_NUM_THREADS=1", "LEAN_PATH="]
#guard environment ["/a:b"] == none
#guard (exitCode 0, exitCode 0x300, exitCode 9, exitCode 0x8b) == (0, 3, -9, -11)
#guard (seconds 1500000000 9).render == "1.500000000" && (seconds 7 6).render == "0.000007" &&
  (seconds 0 9).render == "0.000000000"
#guard ((⟨"p", -9, true, 1, 2, 3, 4⟩ : Phase).record).render ==
  "{\"exit_code\":-9,\"peak_rss_bytes\":4,\"peak_rss_scope\":\"wait4 maximum resident set; not " ++
  "summed concurrent process memory\",\"phase\":\"p\",\"status\":\"failed\"," ++
  "\"system_seconds\":0.000003,\"timed_out\":true,\"user_seconds\":0.000002," ++
  "\"wall_seconds\":0.000000001}"

-- The ledger.
#guard (Coverage.read Coverage.ledger).toOption == some #[
  ("program", "VastitasOracle.FlowCertificate"),
  ("library", "VastitasOracle.FlowCertificate")]

private def entry := Coverage.entry Coverage.ledger
private def failsWith (r : Except String α) (reason : String) : Bool :=
  match r with
  | .ok _ => false
  | .error e => e == reason

#guard (entry "program" "VastitasOracle.FlowCertificate").toOption == some (.obj #[
  ("version", .nat 1), ("sha256", .str (Sha256.digest Coverage.ledger.toUTF8))])
#guard failsWith (entry "library" "VastitasOracle.EntryCertificate")
  "the Fast coverage ledger names another certificate for library"
#guard failsWith (entry "native-object" "VastitasOracle.EntryCertificate")
  "the program is outside the certified fragment: the Fast coverage ledger version 1 does not cover the LLVM publication native-object"

private def altered (old new reason : String) : Bool :=
  let text := Coverage.ledger.replace old new
  text != Coverage.ledger && failsWith (Coverage.read text) reason

private def other := "the Fast coverage ledger names another Lean or nanoda"
private def stale := "the Fast coverage ledger is stale: the nanoda policy or standard axioms changed"
private def forms := "the Fast coverage ledger names other export forms"
#guard altered "\"version\": 1" "\"version\": 2" "the Fast coverage ledger is not version 1"
#guard altered "\"version\": 1" "\"version\": \"1\"" "the Fast coverage ledger is not version 1"
#guard altered "\"version\": 1" "\"version\": 1.0" "the Fast coverage ledger is not version 1"
#guard altered "eb6cafb7" "eb6cafb8" other
#guard altered "nanoda_bin 0.4.19" "nanoda_bin 0.4.20" other
#guard altered "\"policy_sha256\": \"f" "\"policy_sha256\": \"0" stale
#guard altered "\"standard_axioms_sha256\": \"3" "\"standard_axioms_sha256\": \"0" stale
#guard altered "\"strVal\"" "\"strVal\",\n      \"mdata\"" forms
#guard altered "\"quot\",\n" "" forms
#guard altered "\"VastitasOracle.FlowCertificate\"" "\"VastitasProof.Flow\""
  "the Fast coverage ledger names an invalid publication"
#guard altered "\"VastitasOracle.FlowCertificate\"" "\"VastitasOracle.Flow.Certificate\""
  "the Fast coverage ledger names an invalid publication"
#guard altered "\"ledger\": \"vastitas-fast-coverage\"," "\"ledger\": \"vastitas-fast-coverage\", \"cache\": true,"
  "the Fast coverage ledger has other fields"
#guard altered "\"version\": 1," "\"version\": 1, \"version\": 1,"
  "Fast coverage ledger: duplicate JSON field"
#guard (match Coverage.read (Coverage.ledger.take (Coverage.ledger.length / 2)).toString with
  | .ok _ => false
  | .error e => e.startsWith "Fast coverage ledger: invalid JSON at byte ")

-- The audit of a closure. The standard export has 225 records with the names
-- below 40 and the expressions below 171. Further records follow it.
private def export_ (records : List String) : ByteArray :=
  standard ++ (String.join (records.map (· ++ "\n"))).toUTF8

/-- Audit an export that arrives in blocks of `size` bytes. -/
private def run (bytes : ByteArray) (subject : Subject) (partial_ := false) (size := 65536) :
    Except String (Closure × Array String) := do
  let mut stream ← Stream.begin subject (bytes.extract 0 standard.size)
  let mut i := standard.size
  while i < bytes.size do
    stream ← stream.feed subject (bytes.extract i (i + size))
    i := i + size
  stream.finish subject partial_

private def choice : Subject := ⟨["Classical", "choice"], "axiom", none⟩
private def counts (r : Except String (Closure × Array String)) : Option (List Nat) :=
  r.toOption.map fun (c,_) => [c.records, c.expressions, c.declarations, c.references]
private def reason (records : List String) (subject := choice) : String :=
  match run (export_ records) subject with
  | .ok _ => "accepted"
  | .error e => e

private def name (i : Nat) (text : String) : String :=
  s!"\{\"in\":{i},\"str\":\{\"pre\":0,\"str\":{Json.quote text}}}"
private def constant (i name : Nat) : String :=
  s!"\{\"ie\":{i},\"const\":\{\"name\":{name},\"us\":[]}}"
private def theorem_ (name type : Nat) : String :=
  s!"\{\"thm\":\{\"name\":{name},\"type\":{type},\"value\":0,\"levelParams\":[],\"all\":[{name}]}}"
private def definition (name : Nat) (hints := "\"abbrev\"") (safety := "safe") (more := "") : String :=
  s!"\{\"def\":\{\"name\":{name},\"type\":0,\"value\":0,\"levelParams\":[],\"hints\":{hints}," ++
    s!"\"safety\":\"{safety}\",\"all\":[{name}]{more}}}"
private def axiom_ (name : Nat) : String :=
  s!"\{\"axiom\":\{\"name\":{name},\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"

#guard counts (run standard choice) == some [225, 171, 16, 8]
#guard reason [] ⟨["Classical", "choice"], "thm", none⟩ == "missing required declaration"
private def small := [name 40 "T", "{\"ie\":171,\"bvar\":0}", theorem_ 40 0]
#guard [1, 7, 64, 65536].all fun size =>
  counts (run (export_ small) ⟨["T"], "thm", none⟩ (size := size)) == some [228, 172, 17, 9]
#guard ((run standard choice).toOption.map fun (c,_) => (Json.obj c.fields).render) ==
  some ("{\"closed_references\":8,\"declarations\":16,\"expressions\":171,\"records\":225," ++
    "\"standard_axioms\":[\"Classical.choice\",\"Quot.sound\",\"propext\"]}")

-- Records that are no strict JSON, or not terminated.
#guard reason ["{\"in\":40,\"str\":{\"pre\":0,\"str\":\"T\",\"str\":\"U\"}}"] == Json.duplicate
#guard reason ["{\"ie\":171,\"ie\":171,\"bvar\":0}"] == Json.duplicate
#guard reason ["{\"ie\":171,\"bvar\":0.0}"] == "invalid de Bruijn index"
#guard (reason ["{\"ie\":171,\"bvar\":NaN}"]).startsWith "invalid JSON record: "
#guard (reason [""]).startsWith "invalid JSON record: "
#guard failsWith (run (standard ++ "{\"ie\":171,\"bvar\":0}".toUTF8) choice) "unterminated record"
#guard failsWith (run (standard.set! 100 88) choice) "standard axiom closure mismatch"
#guard failsWith (run (standard.extract 0 (standard.size - 1)) choice)
  "standard axiom closure mismatch"

-- Indices, forms and fields.
#guard ["{\"ie\":171,\"app\":{\"fn\":171,\"arg\":0}}", "{\"ie\":171,\"sort\":5}", constant 171 40,
  "{\"in\":40,\"str\":{\"pre\":40,\"str\":\"x\"}}", "{\"ie\":171,\"app\":{\"fn\":-1,\"arg\":0}}",
  "{\"ie\":171,\"app\":{\"fn\":-0,\"arg\":0}}", "{\"ie\":171,\"const\":{\"name\":-0,\"us\":[]}}",
  "{\"ie\":171,\"app\":{\"fn\":0.0,\"arg\":0}}", "{\"ie\":171,\"app\":{\"fn\":true,\"arg\":0}}"].all
  (reason [·] == "dangling or noncanonical index")
#guard [("{\"ie\":172,\"bvar\":0}", "duplicate or skipped expression index"),
  ("{\"il\":6,\"succ\":0}", "duplicate or skipped universe index"),
  ("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"alias\"}}", "invalid name record"),
  ("{\"in\":40,\"num\":{\"pre\":0,\"i\":18446744073709551616}}", "invalid name component"),
  (name 40 "Iff", "duplicate structured name"),
  ("{\"ie\":171,\"future\":{}}", "unsupported expression future"),
  ("{\"future\":true}", "unsupported declaration future"),
  ("{\"ie\":171,\"in\":40,\"bvar\":0}", "unknown or ambiguous fields"),
  ("{\"ie\":171,\"bvar\":0,\"sort\":0}", "ambiguous record"),
  ("{\"ie\":171,\"proj\":{\"idx\":-1,\"struct\":0,\"typeName\":1}}", "invalid projection index"),
  ("{\"ie\":171,\"lam\":{\"name\":0,\"type\":0,\"body\":0,\"binderInfo\":\"other\"}}", "unknown binder"),
  ("[1]", "ambiguous record")].all fun (record,expected) => reason [record] == expected

-- Declarations.
#guard ["Unapproved", "Classical.choice"].all fun text =>
  reason [name 40 text, axiom_ 40] == "nonstandard or ambiguously named axiom"
#guard reason [axiom_ 39] == "duplicate or anonymous declaration"
#guard reason [definition 0] == "duplicate or anonymous declaration"
#guard [definition 40 (safety := "unsafe"), definition 40 (safety := "partial"),
  "{\"opaque\":{\"name\":40,\"type\":0,\"value\":0,\"levelParams\":[],\"isUnsafe\":true,\"all\":[40]}}",
  "{\"opaque\":{\"name\":40,\"type\":0,\"value\":0,\"levelParams\":[],\"isUnsafe\":0,\"all\":[40]}}"].all
  fun record => reason [name 40 "U", record] == "unsafe or partial declaration"
#guard reason [name 40 "U", definition 40 (more := ",\"future\":true")] ==
  "unsupported declaration fields for def"
#guard ["{\"regular\":-1}", "{\"regular\":1,\"x\":0}", "\"other\"", "0"].all fun hints =>
  reason [name 40 "U", definition 40 hints] == "invalid reducibility hints"
#guard ["{\"regular\":3}", "\"opaque\"", "\"abbrev\""].all fun hints =>
  reason [name 40 "U", definition 40 hints] ⟨["U"], "def", none⟩ == "accepted"
#guard reason [name 40 "Q", "{\"quot\":{\"name\":40,\"type\":0,\"levelParams\":[],\"kind\":\"other\"}}"] ==
  "unknown quotient primitive"

-- Missing declarations are an error, or further roots of the next pass. A
-- string and a number stay distinct components.
#guard reason [name 40 "Missing", constant 171 40] ==
  "missing 1 transitive declarations, including Missing"
private def mutual_ := [name 40 "part.with.dot", "{\"in\":41,\"num\":{\"pre\":40,\"i\":7}}",
  "{\"in\":42,\"str\":{\"pre\":40,\"str\":\"7\"}}", constant 171 41, constant 172 42]
#guard ((run (export_ mutual_) choice (partial_ := true)).toOption.map (·.2)) ==
  some #["«part.with.dot».7", "«part.with.dot».«7»"]
#guard reason mutual_ ==
  "missing 2 transitive declarations, including part.with.dot.7, part.with.dot.7"
#guard failsWith (root [.str "a»b"]) "unsupported escape in a mutual declaration name"
private def many (n : Nat) (text : String) : List String :=
  (List.range n).map fun i => name (40 + i) s!"{text}{i}"
private def uses (n : Nat) : List String :=
  (List.range n).map fun i => constant (171 + i) (40 + i)
#guard ((run (export_ (many 2048 "m" ++ uses 2048)) choice (partial_ := true)).toOption.map
  (·.2.size)) == some 2048
#guard failsWith (run (export_ (many 2049 "m" ++ uses 2049)) choice (partial_ := true))
  "unsupported size of mutual closure"
private def long := String.ofList (List.replicate 1000 'x')
-- Each root is `«x…xN»` and a separator: 1006 bytes for one digit, else 1007.
#guard (run (export_ (many 65 long ++ uses 65)) choice (partial_ := true)).toOption.isSome
#guard failsWith (run (export_ (many 66 long ++ uses 66)) choice (partial_ := true))
  "unsupported size of mutual closure"
#guard reason ["{\"ie\":171,\"strVal\":\"text\"}"] == "missing literal type"
#guard [("\"42\"", "missing literal type"), ("\"\"", "invalid literal"), ("\"4a\"", "invalid literal"),
  ("\"\u0664\"", "invalid literal"), ("42", "invalid literal")].all fun (literal,expected) =>
  reason [s!"\{\"ie\":171,\"natVal\":{literal}}"] == expected
-- Deep names stay linear in the records.
#guard counts (run (export_ ((List.range 8192).map fun i =>
  let pre := if i == 0 then 0 else 39 + i
  s!"\{\"in\":{40 + i},\"str\":\{\"pre\":{pre},\"str\":\"part\"}}")) choice) ==
  some [225 + 8192, 171, 16, 8]

-- After the authority only the proof of the goal may follow.
private def goal := [name 40 "Goal", definition 40]
private def proof : Subject := ⟨["Proof"], "thm", some (227, ["Goal"])⟩
private def sealed (records : List String) (subject := proof) := reason (goal ++ records) subject
private def surprise := "unexpected declaration or proof subject after authority"
#guard counts (run (export_ (goal ++ [name 41 "Proof", constant 171 40, theorem_ 41 171])) proof) ==
  some [230, 172, 18, 10]
#guard sealed [name 41 "Proof", constant 171 40, definition 41] == surprise
#guard sealed [name 41 "Proof", constant 171 40, theorem_ 41 0] == surprise
#guard sealed [name 41 "Proof", name 42 "Other", constant 171 40, theorem_ 41 171, theorem_ 42 171] ==
  surprise
#guard sealed [name 41 "Proof", constant 171 40, theorem_ 41 171, theorem_ 41 171] == surprise
#guard sealed [name 41 "Proof", constant 171 40, axiom_ 41] == surprise
#guard sealed ["{\"inductive\":{\"types\":[],\"ctors\":[],\"recs\":[]}}"] ==
  "inductive declaration after authority"
#guard sealed [] == "missing required declaration"
-- Inside the suffix even the definition of the goal is unexpected.
#guard sealed [] ⟨["Goal"], "def", some (225, ["Goal"])⟩ == surprise
-- A proof that belongs to the authority does not count.
#guard reason (goal ++ [name 41 "Proof", constant 171 40, theorem_ 41 171])
  ⟨["Proof"], "thm", some (230, ["Goal"])⟩ == "missing proof of the current obligation"

-- The success message of the checker.
private def checks (output : String) (count : Nat) (log := "") : Bool :=
  confirms output.toUTF8 log.toUTF8 count
private def success := "Checked 1371 declarations with no errors\n"
#guard checks success 1371
#guard checks success 1371 " \n\t\x1c\u00a0\u3000"
#guard !checks success 1371 "warning\n"
#guard !checks success 1371 "\ufffd"
#guard !checks success 1370
#guard !checks "Checked 0 declarations with no errors\n" 0
#guard !checks "Checked 01 declarations with no errors\n" 1
#guard !checks "Checked +1 declarations with no errors\n" 1
#guard !checks "Checked 1371 declarations with no errors" 1371
#guard !checks (success ++ "\n") 1371
#guard !checks (" " ++ success) 1371
#guard !confirms success.toUTF8 ⟨#[32,0xff,32]⟩ 1371
#guard !confirms success.toUTF8 ⟨#[32,0xe3,0x80]⟩ 1371
#guard [4799, 8191, 65535].all fun n =>
  let log := String.ofList (List.replicate n ' ') ++ "\u3000\n"
  checks success 1371 log && !checks success 1371 (log ++ "warning\n")

-- The files that go with the capture, up to both limits of a worker. The byte
-- limit is inclusive, and a larger file has a worker of its own.
private def limit := traceBytesPerWorker
#guard traceGroups #[] == #[#[]]
#guard traceGroups #[77, 120, 64] == #[#[0, 1, 2]]
#guard traceGroups #[limit - 1, 1, 1, limit] == #[#[0, 1], #[2], #[3]]
#guard traceGroups (Array.replicate 5 (limit / 2)) == #[#[0, 1], #[2, 3], #[4]]
#guard traceGroups #[16 * limit, 10, limit + 1, 20] == #[#[1, 3], #[0], #[2]]
#guard traceGroups (Array.replicate 4 (16 * limit)) == #[#[], #[0], #[1], #[2], #[3]]
#guard
  let count := tracesPerWorker
  traceGroups (Array.replicate (2 * count + 1) 80) ==
    #[Array.range count, Array.range' count count, #[2 * count]]
-- Every file is in one group.
#guard
  let sizes := #[3, limit, 9, limit + 7, limit / 2, limit / 2, 5]
  let groups := traceGroups sizes
  groups.flatten.qsort (· < ·) == Array.range sizes.size &&
    groups.all fun g => g.size == 1 || (g.map (sizes[·]!)).sum ≤ limit
-- The arguments of a file have at most 44 bytes with their spaces, because an
-- offset stays below the input limit of 64 MiB.
#guard "scan scan8192.txt 67108864 scan8192.jsonl ".utf8ByteSize ≤ 44 && tracesPerWorker * 44 < 65536

-- Only the standard axioms certify.
#guard ["'VastitasProof.checked' does not depend on any axioms\n",
  "'VastitasProof.checked' depends on axioms: [propext, Classical.choice, Quot.sound]\n"].all
  certifiedAxioms
#guard ["'VastitasProof.checked' depends on axioms: [propext, sorryAx]\n",
  "'VastitasProof.other' does not depend on any axioms\n",
  "'VastitasProof.checked' depends on axioms: [propext]] [x]\n",
  "'VastitasProof.checked' does not depend on any axioms\nmore\n", ""].all (!certifiedAxioms ·)

-- A transfer preserves the widths and order of both components.
private def transfers (text : String) : Option String :=
  (Json.parse text).toOption.bind fun rows => (flowTransfers (.obj #[("transfers", rows)])).toOption
#guard transfers r#"[[0,"f32",4294967295],[99999,"z64",18446744073709551615,0]]"# ==
  some "some [(0, .f32 4294967295), (99999, .complexF64 18446744073709551615 0)]"
#guard [r#"[[0,"f32",4294967296]]"#, r#"[[0,"z64",0,18446744073709551616]]"#,
  r#"[[0,"z32",1]]"#, r#"[[100000,"f64",0]]"#, r#"[[0,"f64",0],[0,"z32",0,1]]"#,
  r#"[[0,"f64",0,0]]"#, r#"[[0,"f16",0]]"#, "[[]]", "{}"].all (transfers · |>.isNone)

-- The certified fragment, and the publication that the driver expects.
private def llvm (changes : Array (String × Json) := #[]) : Json :=
  let fields : Array (String × Json) := #[("kind", .str "program"),
    ("triple", .str "t"), ("layout", .str "l"), ("verification_endpoint", .str "modeled-llvm-bytes"),
    ("verifier", .str "compiled-lean-checker"), ("official_kernel_checked", .bool false),
    ("native_generated", .bool false), ("loops", .bool false), ("stops", .bool false), ("external_cells", .bool false),
    ("ir", .str "define"), ("runtime", .arr #[])]
  .obj (fields.map fun (key,value) => (key, ((changes.find? (·.1 == key)).map (·.2)).getD value))
private def refusal (changes : Array (String × Json)) : Option String :=
  match certifiedKind (llvm changes) "t" "l" with
  | .ok _ => none
  | .error e => some e
#guard (certifiedKind (llvm) "t" "l").toOption == some .program
#guard refusal #[("loops", .bool true)] ==
  some ("the program is outside the certified fragment: no certificate covers a module with a " ++
    "backward edge, which a loop makes (issue 1200)")
#guard (refusal #[("external_cells", .bool true)]).any
  (·.endsWith "no certificate covers a cell read whose value depends on an external numerical operation")
#guard refusal #[("stops", .bool true)] ==
  some ("the program is outside the certified fragment: no certificate covers a run that stops at a guard " ++
    "of storage with run-time extents")
#guard [("triple", .str "u"), ("layout", .null), ("verification_endpoint", .str ""),
    ("verifier", .str "other"), ("official_kernel_checked", .bool true),
    ("native_generated", .null), ("loops", .null), ("stops", .null), ("external_cells", .null)].all fun change =>
  refusal #[change] == some "expected the compiled checker's LLVM publication for this target"
#guard ["program", "library"].all fun kind =>
  (refusal #[("kind", .str kind), ("runtime", .arr #[.str "exact", .str "primitive"])]).any
    (·.endsWith "no certificate covers the runtime calls of indexed primitives")
#guard (refusal #[("runtime", .null)]).isSome
-- Only a capture worker that reports the sources of this compiler belongs to it.
private def checked (sources : String) (model : Array (String × Json)) : IO Bool := do
  let oracle : Oracle := ⟨"/o/lean".toUTF8, "/o/l".toUTF8, "/o/k".toUTF8⟩
  match ← (oracle.check ⟨"/d".toUTF8, sources, #[], ""⟩ (.obj model)).toBaseIO with
  | .ok _ => return true
  | .error e =>
    unless e.toString == "the proof oracle /o/lean was compiled from other sources than those of " ++
        "this compiler; run `lake -d /o/lean build VastitasOracle.Capture` again, or set " ++
        "VASTITAS_ORACLE_ROOT to the `lean` directory of a full checkout of the same version" do
      throw e
    return false
#eval show IO Unit from do
  unless ← checked "0f" #[("oracle", .str "0f")] do throw (.userError "refused its own oracle")
  for model in [#[], #[("oracle", .str "0e")], #[("oracle", .null)]] do
    if ← checked "0f" model then throw (.userError "accepted another oracle")
-- The ledger covers each kind of publication with its certificate, and a model
-- has the name of its kind.
#guard (match Coverage.read Coverage.ledger with
  | .ok publications => publications.all fun (kind,certificate) =>
    (Kind.published kind).any fun k =>
      certificate == s!"VastitasOracle.{certificateNamespace}" && Kind.named k.name == k
  | .error _ => false)

end Vastitas.Host.Verification.Tests
