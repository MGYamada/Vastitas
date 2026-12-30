import tests.common

/-! Observe file operations through the public compiler. The differential
test emits the same calls in both languages from one operation list. Only
guaranteed results enter the trace, never capacity, syscall counts, or the
contents of a destination after a failed exact read. -/
namespace Vastitas.Test.FileIO
open System (FilePath)

private def imports := ["fs", "fs::File", "fs::OpenOptions", "io", "io::Read",
  "io::Write", "io::Seek", "io::SeekFrom", "io::BufRead", "io::BufReader",
  "io::BufWriter", "io::ErrorKind"]

private def uses (library : String) :=
  String.join (imports.map fun n => "use " ++ library ++ "::" ++ n ++ ";\n")

private def program (body : String) (helpers := "") :=
  uses "monad" ++ "use monad::io::println;\nuse monad::error::exit_status;\n" ++ helpers ++
  "\nfn run(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out), io.fs} {\n" ++
  body ++ "\nOk(0)\n}\nfn main() -> StdIO<Int> { bind(StdIO::from_fn(run), exit_status) }\n"

private def compile (s : Scratch) (source : String) (std := false) : IO FilePath := do
  let src ← s.write "main.vast" source
  let stdlib := (← root) / "stdlib"
  let extra := if std then #["--dep",s!"std={stdlib}"] else #[]
  let args := #[src.toString, "--dep", s!"monad={(← root) / "monad"}"] ++ extra
  let output := s.path / "native"
  let compiler ← cli
  success (← ((compiler.arg "check").args args).output)
  success (← ((compiler.args #["check", "--native"]).args args).output)
  success (← (((compiler.arg "build").args args).arg "-o" |>.arg output).output)
  return output

@[test] def unix_paths_keep_raw_bytes_and_errors_keep_their_source : IO Unit := do
  prepareStdlibPackage
  let s ← Scratch.empty "unix path"
  let src ← s.write "names.vast" r#"
use std::ffi::OsStr;
use std::ffi::OsString;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::ffi::OsStringExt;
use std::path::Path;
use std::path::PathBuf;
use monad::io::ErrorKind;
use monad::io::println;
use monad::error::exit_status;
fn run(out: &mut StdOut) -> Result<Int, IOError> !{io.stdout(out)} {
    let name = OsStr::from_bytes(&[97,255]);
    let path = Path::new(name);
    let invalid = match path.to_str() { Some(_) => false, None => true };
    let raw = path.to_path_buf().into_os_string().into_vec();
    let owned = OsString::from_vec(raw);
    let same = owned.as_bytes() == &[97,255];
    let utf = PathBuf::from("aあ");
    let valid = match utf.as_path().to_str() { Some(x) => x == "aあ", None => false };
    let io = IOError::from_raw_os_error(2);
    let missing = match io.kind() { ErrorKind::NotFound => true, _ => false };
    let code = match io.raw_os_error() { Some(x) => int(x), None => -1 };
    let eof = IOError::UnexpectedEOF;
    let plain = match eof.raw_os_error() { Some(_) => false, None => true };
    let kind = eof.kind() == ErrorKind::UnexpectedEof;
    println!("{invalid} {same} {valid} {missing} {code} {plain} {kind}");
    Ok(0)
}
fn main() -> StdIO<Int> { bind(StdIO::from_fn(run), exit_status) }"#
  let args := #[src.toString,"--dep",s!"monad={(← root) / "monad"}","--dep",s!"std={(← root) / "stdlib"}"]
  let exe := s.path / "names"
  success (← (((← cli).arg "build").args args |>.arg "-o" |>.arg exe).output)
  let out ← (Command.new exe).output
  success out
  expect! out.out == "true true true true 2 true true\n"

private structure Trace where
  events : String
  bytes : ByteArray
  deriving BEq

private instance : Repr Trace where
  reprPrec t _ := repr (t.events, t.bytes.size, t.bytes.data.extract 0 32)

private def trace (exe : FilePath) (input : ByteArray) : IO Trace := do
  scratch "file operations" fun dir => do
    IO.FS.writeBinFile (dir / "data") input
    let out ← ((Command.new exe).within dir).output (some 15)
    success out
    expect! out.stderr.isEmpty, out.err
    return ⟨out.out, ← IO.FS.readBinFile (dir / "data")⟩

@[test] def observations_include_bytes_positions_and_error_kinds : IO Unit := do
  let t : Trace := ⟨"3\nNotFound\n", ⟨#[0, 255, 2]⟩⟩
  expect! t != {t with bytes := ⟨#[0, 254, 2]⟩}
  expect! t != {t with events := "3\nAlreadyExists\n"}
  expect! t != {t with events := "2\nNotFound\n"}

/-- A test operation is independent of both runtime implementations. -/
private inductive Step where
  | open (name : String) (append : Bool)
  | seek (file : String) (start : Nat)
  | write (file : String) (bytes : List UInt8)
  | position (file : String)
  | checkError (path kind : String)
  | copy (fromFile toFile : String) (capacity : Nat)
  | readBack (path : String)

private def call (name : String) (args : List String) :=
  name ++ "(" ++ String.intercalate ", " args ++ ")"

private def statement (binding expr : String) :=
  (if binding.isEmpty then "" else "let " ++ binding ++ " = ") ++ expr ++ ";\n"

private def observe (expr : String) := statement "" (call "println!" ["\"{}\"",expr])

private def Step.render : Step → String
  | .open name append =>
    let opts := call "OpenOptions::new" []
    let flags := call (opts ++ (if append then ".append" else ".write")) ["true"]
    statement ("mut " ++ name) (call (flags ++ ".open") ["\"data\""] ++ "?")
  | .seek file start => observe (call (file ++ ".seek") [call "SeekFrom::Start" [toString start]] ++ "?")
  | .write file bytes => statement "" (call (file ++ ".write_all") ["&" ++ toString bytes] ++ "?")
  | .position file => observe (call (file ++ ".stream_position") [] ++ "?")
  | .checkError path kind =>
    let op := call "File::open" [reprStr path]
    observe ("match " ++ op ++ " { Ok(_) => false, Err(e) => " ++
      call "e.kind" [] ++ " == ErrorKind::" ++ kind ++ " }")
  | .copy fromFile toFile capacity =>
    let reader := call "BufReader::with_capacity" [toString capacity, call "File::open" [reprStr fromFile] ++ "?"]
    let writer := call "BufWriter::with_capacity" [toString capacity, call "File::create" [reprStr toFile] ++ "?"]
    statement "mut src" reader ++ statement "mut dst" writer ++
      observe (call "io::copy" ["&mut src","&mut dst"] ++ "?") ++ statement "" (call "dst.flush" [] ++ "?")
  | .readBack path =>
    statement "content" (call "fs::read" [reprStr path] ++ "?") ++
    statement "" (call "fs::write" ["\"data\"","&content"] ++ "?")

private def script : List Step := [
  .checkError "absent" "NotFound", .open "edit" false, .seek "edit" 0,
  .write "edit" [0,255], .position "edit", .open "log" true, .seek "log" 0,
  .write "log" [88], .copy "data" "copied" 3, .readBack "copied"]

private def body := String.join (script.map Step.render)

/-- Generate only the entry signature and success value of the reference.
There is no secondary implementation of the operations or verdict in Rust. -/
private def reference (s : Scratch) (scriptBody := body) (extra := "") : IO FilePath := do
  let unit := call "" []
  let result := "io::Result" ++ "<" ++ unit ++ ">"
  let src ← s.write "reference.rs" (uses "std" ++ extra ++ "fn " ++ call "main" [] ++ " -> " ++
    result ++ " {\n" ++ scriptBody ++ call "Ok" [unit] ++ "\n}\n")
  let exe := s.path / "reference"
  let pin := (← read "rust-toolchain.toml").splitOn "\"" |>.getD 1 ""
  let compiler := (Command.new "rustup").args #["run", pin, "rustc"]
  success (← (compiler.args #["--edition=2021", src.toString, "-o", exe.toString]).output)
  return exe

private def inputs : Array ByteArray :=
  #[.empty, "abc".toUTF8, "Aあ\n".toUTF8, ⟨(Array.range 8193).map Nat.toUInt8⟩]

private def expected (input : ByteArray) : Trace :=
  let data := ByteArray.mk #[0,255] ++ input.extract 2 input.size ++ ByteArray.mk #[88]
  ⟨s!"true\n0\n2\n0\n{data.size}\n", data⟩

@[test] def files_match_the_public_observations : IO Unit := do
  let s ← Scratch.empty "native file operations"
  let native ← compile s (program body)
  for input in inputs do expect! (← trace native input) == expected input

@[test ignore "requires the pinned Rust toolchain"]
def reference_checks_the_file_fixture : IO Unit := do
  let s ← Scratch.empty "rust file reference"
  let exe ← reference s
  let native ← compile s (program body)
  for input in inputs do
    let obs ← trace exe input
    expect! obs == expected input
    expect! (← trace native input) == obs

private def checkData (src events : String) (start finish : ByteArray) (helpers := "")
    (place : String := by exact here%) : IO Unit := do
  let s ← Scratch.empty "file behavior"
  let result ← trace (← compile s (program src helpers)) start
  unless result == ⟨events,finish⟩ do Harness.fail place s!"unexpected result {repr result}"

@[test] def readers_preserve_the_logical_position_and_append_to_destinations : IO Unit := do
  let input := "abcdef".toUTF8
  checkData r#"
    let mut r = BufReader::with_capacity(4, File::open("data")?);
    let buf = r.fill_buf()?;
    println!("{} {}", buf.len(), buf == &[97,98,99,100]);
    r.consume(1);
    println!("{}", r.stream_position()?);
    let n = r.seek(SeekFrom::Current(0))?;
    let mut f = r.into_inner();
    let mut b: Vec<U8> = [0; 1];
    f.read_exact(&mut b)?;
    println!("{} {}", n, b == &[98]);
    let mut text = "prefix:";
    println!("{}", f.read_to_string(&mut text)?);
    println!("{}", text);
    f.rewind()?;
    let mut reader = BufReader::with_capacity(2, f);
    let k = reader.read_until(99, &mut b)?;
    println!("{} {}", k, b == &[98,97,98,99]);
    let n2 = reader.read_line(&mut text)?;
    println!("{} {}", n2, text);
    println!("{}", reader.read_line(&mut text)?);"#
    "4 true\n1\n1 true\n4\nprefix:cdef\n3 true\n3 prefix:cdefdef\n0\n" input input

@[test] def moving_a_file_transfers_the_drop_point_through_scopes_and_results : IO Unit := do
  checkData r#"
    let f = File::create("data")?;
    { let mut w = BufWriter::new(f); w.write_all(&[1,2])?; };
    let done = fs::read("data")?;
    println!("{}", done.len());
    let next = OpenOptions::new().append(true).open("data");
    match next {
        Ok(owned) => {
            { let mut logged = BufWriter::new(owned); logged.write_all(&[3])?; };
            println!("{}", fs::read("data")?.len());
        },
        Err(e) => Err(e)?,
    };
    append_one(OpenOptions::new().append(true).open("data")?)?;
    println!("{}", fs::read("data")?.len());"#
    "2\n3\n4\n" "old".toUTF8 ⟨#[1,2,3,4]⟩ r#"
fn append_one(f: File) -> Result<Unit, IOError> !{io.file(f)} {
    { let mut w = BufWriter::new(f); w.write_all(&[4])?; };
    Ok(())
}"#

@[test] def binary_and_utf8_have_distinct_failure_and_eof_rules : IO Unit := do
  let input : ByteArray := ⟨#[0,255]⟩
  checkData r#"
    let bytes = fs::read("data")?;
    let bad = match fs::read_to_string("data") {
        Err(e) => e.kind() == ErrorKind::InvalidData,
        Ok(_) => false
    };
    let mut f = File::open("data")?;
    let mut text = "unchanged";
    let unchanged = match f.read_to_string(&mut text) {
        Err(e) => e.kind() == ErrorKind::InvalidData,
        Ok(_) => false
    };
    f.rewind()?;
    let mut v: Vec<U8> = [17; 3];
    let n = f.read(&mut v[1..])?;
    println!("{bad} {unchanged} {text} {n} {}", v == &[17,0,255]);
    println!("{}", f.read(&mut v[..0])?);
    f.read_exact(&mut v[..0])?;
    f.rewind()?;
    let eof = match f.read_exact(&mut v) {
        Err(e) => e.kind() == ErrorKind::UnexpectedEof,
        Ok(_) => false
    };
    println!("{eof}");
    f.rewind()?;
    let mut all: Vec<U8> = [1];
    let m = f.read_to_end(&mut all)?;
    println!("{m} {}", all == &[1,0,255]);
    fs::write("data", &bytes)?;"#
    "true true unchanged 2 true\n0\ntrue\n2 true\n" input input

@[test] def open_options_apply_at_open_and_append_overrides_the_write_offset : IO Unit := do
  checkData r#"
    let bad = match OpenOptions::new().open("data") {
        Err(e) => e.kind() == ErrorKind::InvalidInput, Ok(_) => false
    };
    let mut options = File::options();
    options.read(true).write(true).truncate(true);
    options.truncate(false);
    let mut f = options.open("data")?;
    let count = f.write(&[88])?;
    let text = fs::read_to_string("data")?;
    let pos = f.seek(SeekFrom::End(-1))?;
    let negative = match f.seek(SeekFrom::Current(-3)) {
        Err(e) => e.kind() == ErrorKind::InvalidInput, Ok(_) => false
    };
    println!("{bad} {count} {text} {pos} {negative}");
    let mut log = OpenOptions::new().append(true).open("data")?;
    log.rewind()?;
    log.write_all(&[88])?;
    let exists = match File::create_new("data") {
        Err(e) => e.kind() == ErrorKind::AlreadyExists, Ok(_) => false
    };
    let mut created = OpenOptions::new().create_new(true).write(true).open("fresh")?;
    created.write_all(&[])?;
    let clash = match OpenOptions::new().write(true).create_new(true).open("fresh") {
        Err(e) => e.kind() == ErrorKind::AlreadyExists, Ok(_) => false
    };
    println!("{exists} {clash}");"#
    "true 1 Xbc 2 true\ntrue true\n" "abc".toUTF8 "XbcX".toUTF8

@[test] def writer_seek_flushes_and_into_inner_returns_the_open_file : IO Unit := do
  checkData r#"
    let mut w = BufWriter::with_capacity(8, File::create("data")?);
    w.write_all(&[97,98,99])?;
    println!("{} {}", w.capacity(), w.buffer().len());
    w.rewind()?;
    w.write_all(&[88])?;
    let mut f: File = w.into_inner()?;
    println!("{}", f.stream_position()?);
    f.flush()?;"#
    "8 3\n1\n" .empty "Xbc".toUTF8

@[test] def passed_handles_grant_access_to_two_distinct_open_files : IO Unit := do
  let input : ByteArray := ⟨(Array.range 131085).map Nat.toUInt8⟩
  checkData r#"
    let mut a = File::open("data")?;
    let mut b = File::create("copy")?;
    println!("{}", transfer(&mut a, &mut b)?);
    fs::write("data", &fs::read("copy")?)?;"#
    "131085\n" input input r#"
fn transfer(src: &mut File, dst: &mut File) -> Result<U64, IOError> !{io.file(src), io.file(dst)} {
    io::copy(src, dst)
}"#

private def transferDecl := r#"
fn transfer(src: &mut File, dst: &mut File) -> Result<U64, IOError> !{io.file(src), io.file(dst)} {
    io::copy(src, dst)
}"#

@[test] def file_authority_is_never_inferred_from_streams_or_hidden_in_callbacks : IO Unit := do
  let s ← Scratch.empty "file effects"
  let task := r#"
fn create() -> Result<Int, IOError> !{io.fs} {
    let file = File::create("never")?;
    Ok(0)
}
pub fn forward(m: StdIO<Int>) -> StdIO<Int> !{result(effects(m))} { m }
pub fn plan() -> StdIO<Int> !{result(io.fs)} {
    forward(bind(StdIO::from_fn(create), exit_status))
}"#
  let source := program "" task
  let file ← s.write "effects.vast" source
  let compiler ← s.cli
  let args := #[file.toString, "--dep", s!"monad={(← root) / "monad"}"]
  success (← ((compiler.arg "check").args args).output)
  for bad in #[
      task.replace "result(io.fs)" "result(io.stdin, io.stdout, io.stderr)",
      task.replace "effects(m)" "io.stdin, io.stdout, io.stderr",
      task.replace "!{io.fs}" "",
      task ++ "fn missing() -> Result<Int, IOError> { create() }",
      r#"fn all(a: &mut StdIn, b: &mut StdOut, c: &mut StdErr) -> Result<File, IOError>
          !{io.stdin(a), io.stdout(b), io.stderr(c)} { File::open("never") }"#,
      r#"fn sneak(f: &mut File) -> Result<File, IOError> !{io.file(f)} { File::open("never") }"#,
      r#"fn missing(f: &mut File) -> Result<Unit, IOError> { f.flush() }"#,
      r#"fn missing(f: &mut File) -> Result<Unit, IOError> !{io.fs} { f.flush() }"#,
      r#"fn extra(n: Int) -> Int !{io.file(n)} { 1 }"#,
      r#"fn call() -> Result<Vec<U8>, IOError> { fs::read("never") }"#,
      r#"fn next(n: Int) -> StdIO<Int> !{io.fs} { let v = File::open("never");
          match v { Ok(_) => pure(n), Err(_) => pure(0) } }
          pub fn task() -> StdIO<Int> !{result()} { bind(pure(1), next) }"#,
      r#"fn mutate(f: &mut File, data: &mut Vec<U8>) -> Result<Unit, IOError>
          !{io.file(f)} { f.read_exact(&mut data) }"#,
      r#"fn later(f: &mut File) -> Int !{io.file(f)} { 0 }
          fn alias() -> StdIO<Int> { StdIO::from_fn(later) }"#] do
    discard <| s.write "effects.vast" (program "" bad)
    discard <| expectCode (← ((compiler.arg "check").args args).output)
      (if bad.contains "from_fn(later)" then "E_FUNCTION" else "E_EFFECT")
  expect! !(← (s.path / "never").pathExists)

@[test] def a_move_or_exclusive_borrow_invalidates_stale_uses : IO Unit := do
  let s ← Scratch.empty "file ownership"
  let previous ← s.write "keep" "previous"
  let compiler ← s.cli
  let opened := "let mut f = File::open(\"data\")?; "
  let buffered := opened ++ "let mut r = BufReader::new(f); "
  for (body, expected) in #[
      (opened ++ "let n = transfer(&mut f, &mut f)?;", "E_BORROW"),
      (opened ++ "let n = io::copy(&mut f, &mut f)?;", "E_BORROW"),
      (opened ++ "let g = f; f.flush()?;", "E_MOVE"),
      (opened ++ "let r = Some(f); let x = f;", "E_MOVE"),
      (opened ++ "let r = BufReader::new(f); f.rewind()?;", "E_MOVE"),
      (opened ++ "if true { let g = f; } else { };", "E_MOVE"),
      (opened ++ "for i in 0..2 { let g = f; }", "E_MOVE"),
      (opened ++ "let w = BufWriter::new(f); let x = w.into_inner()?; let _ = w;", "E_MOVE"),
      (opened ++ "let s = f.fill_buf()?;", "E_TYPE"),
      (buffered ++ "r.write_all(&[0])?;", "E_TYPE"),
      (buffered ++ "let s = r.fill_buf()?; r.consume(1); let n = s.len();", "E_BORROW"),
      (buffered ++ "let s = r.fill_buf()?; r.rewind()?; let n = s.len();", "E_BORROW"),
      (buffered ++ "let s = r.fill_buf()?; let f2 = r.into_inner(); let n = s.len();", "E_BORROW"),
      ("let mut v: Vec<U8> = [0]; let mut f = File::open(\"data\")?; " ++
        "let b = &v; f.read_exact(&mut v)?; let _ = b;", "E_BORROW"),
      ("let p = OpenOptions::new().read(true);", "E_EFFECT"),
      ("let r = BufReader::new(42);", "E_TYPE"),
      ("let f = File::open(\"data\")?; let _ = f.stream_position()?;", "E_BORROW"),
      ("let _ = File::open(\"data\");", "E_UNUSED"),
      ("let _ = _fs_read(\"data\")?;", "E_NAME")] do
    let file ← s.write "bad.vast" (program body transferDecl)
    let args := #[file.toString, "--dep", s!"monad={(← root) / "monad"}"]
    for flags in #[#["check"], #["check","--native"], #["build","-o",previous.toString]] do
      discard <| expectCode (← (compiler.args (flags ++ args)).output) expected
    expect! (← read previous) == "previous"

@[test] def file_declarations_are_replayed_from_the_physical_source : IO Unit := do
  let s ← Scratch.empty "file protocol"
  let original := program "fs::write(\"not-during-check\", &[1])?;"
  let file ← s.write "source.vast" original
  let args := #[file.toString,"--dep",s!"monad={(← root) / "monad"}"]
  let command := ((← s.cli).arg "check").args args
  let wire ← capturedWire command 10
  let target := #["x86_64-unknown-linux-gnu","e-m:e-i64:64-n8:16:32:64-S128"]
  let native := #["llvm-build"] ++ target
  let checked ← kernelWithArgs wire native
  expect! checked["ok"] == true
  expect! checked == (← kernelWithArgs wire (#["llvm-check"] ++ target))
  let mutations : Array (Place → IO Unit) := #[
    fun p => p["effects"]["files"][0]["tokens"][0][0].set (json% "io.fs"),
    fun p => p["effects"]["files"][0]["package"].set (json% "vastitas_monad"),
    fun p => p["effects"]["files"][0]["path"].set (json% ["fs"]),
    fun p => p["effects"]["files"][0]["tokens"][1][1].set (json% 0)]
  for change in mutations do
    let p ← Place.of wire
    change p
    assertWireRejected (← kernelWithArgs (← p.get) native) "E_PROTOCOL"
  discard <| s.write "source.vast" (original.replace ", io.fs" "")
  let bad ← capturedWire command 10
  for action in #[#["check"], #["check-entry"], #["llvm-check"] ++ target, native] do
    assertWireRejected (← kernelWithArgs bad action) "E_EFFECT"
  expect! !(← (s.path / "not-during-check").pathExists)

/-- Reuse both the checked program object and the production runtime.
Only the POSIX symbols of that runtime are interposed. -/
@[test] def host_faults_preserve_progress_handles_and_recoverable_writers : IO Unit := do
  let s ← Scratch.empty "file faults"
  let repo ← root
  let wrapper ← s.write "observe" ("#!/bin/sh\nset -eu\n" ++
    "for arg do case \"$arg\" in */runtime.o) d=$(dirname \"$arg\")\n" ++
    "cp \"$d/runtime.ll\" \"$d/program.o\" \"$OBSERVE/\" ;; esac; done\nexec cc \"$@\"\n")
  chmod wrapper "700"
  let build := (← cli).args #["build", "tests/fixtures/file-io/faults.vast", "--dep", "monad=./monad",
    "--native-cc",wrapper.toString,"-o",(s.path / "probe").toString]
  success (← ((build.within repo).env "OBSERVE" s.path).output)
  let runtime := s.path / "runtime.ll"
  let mut ir ← read runtime
  for name in #["open","close","read","write"] do
    expect! ir.contains s!"@{name}("
    ir := ir.replace s!"@{name}(" s!"@fixture_{name}("
  IO.FS.writeFile runtime ir
  let obj := s.path / "faults.o"
  let exe := s.path / "faults"
  success (← (((Command.new "cc").within repo).args #["-std=c11","-O2","-Wall","-Wextra","-Werror",
    "-c","tests/fixtures/file-io/faults.c","-o",obj.toString]).output)
  success (← (((Command.new "leanc").within repo).args #["-O2",obj.toString,
    (s.path / "program.o").toString,runtime.toString,"-o",exe.toString]).output)
  let verify := (← IO.getEnv "VASTITAS_FILE_IO_VALGRIND") == some "1"
  let run := if verify then (Command.new "valgrind").args #["--error-exitcode=91","--leak-check=full",
    "--errors-for-leak-kinds=definite,indirect","--track-origins=yes",exe.toString] else Command.new exe
  let result ← (run.within s.path).output (some (if verify then 90 else 10))
  success result
  expect! result.out == "2 true 1 true 1 true\ntrue 5 4\n5 true true 5\n5 true 5 beforeA\n", result.out

@[test] def checked_builds_never_execute_file_operations_and_all_entry_forms_copy : IO Unit := do
  let s ← Scratch.empty "copy entry modes"
  let pkg := (← root) / "examples/packages/file-io"
  let source := pkg / "src/main.vast"
  let (imports, rest) ← ((← read source).splitOnce? "fn transfer").must
  let (helper, entry) ← (rest.splitOnce? "fn run").must
  let flat ← s.write "flat.vast" (imports ++ "fn run" ++ entry)
  let lib ← s.write "helper.vast" ("fn transfer" ++ helper)
  let data : ByteArray := ⟨(Array.range 65537).map Nat.toUInt8⟩
  let dep := #["--dep",s!"monad={(← root) / "monad"}"]
  let compiler ← s.cli
  for args in #[#[source.toString] ++ dep, #[flat.toString,"--lib",lib.toString] ++ dep,
      #["--manifest-path",(pkg / "Vastitas.toml").toString]] do
    let dir ← Scratch.empty "copy binary"
    let exe := dir.path / "copy"
    for flags in #[#["check"], #["check","--native"], #["build","-o",exe.toString]] do
      success (← (compiler.args (flags ++ args)).output)
    IO.FS.writeBinFile (dir.path / "in") data
    let run := ((Command.new exe).within dir.path).stdin "in out\n".toUTF8
    let out ← run.output
    success out
    expect! out.out == "65537\n" && out.stderr.isEmpty
    IO.FS.writeFile (dir.path / "in") "different"
    expect! (← ran (← run.output)) == exits 1
    expect! (← IO.FS.readBinFile (dir.path / "out")) == data
  let create ← s.write "create.vast" (program "fs::write(\"sentinel\", \"changed\")?;")
  let sentinel ← s.write "sentinel" "unchanged"
  for flags in #[#["check"], #["check","--native"], #["build","-o","write"]] do
    let cmd := compiler.args (flags ++ #[create.toString] ++ dep)
    success (← cmd.output)
    expect! (← read sentinel) == "unchanged"
  success (← ((Command.new (s.path / "write")).within s.path).output)
  expect! (← read sentinel) == "changed"

private def unixImports := "use std::ffi::OsStr;\nuse std::os::unix::ffi::OsStrExt;\n"
private def unixOperations :=
  let bytes := fun (xs : List UInt8) => "&" ++ toString xs
  let path := fun xs => call "OsStr::from_bytes" [bytes xs]
  let bad := call "File::open" [path [100,97,116,97,0,88]]
  let odd := path [111,100,100,255]
  let write := call "fs::write" [odd,bytes [0,255]]
  let read := call "fs::read" [odd] ++ "?"
  let code := "match " ++ call "e.raw_os_error" [] ++ " { Some(n) => n, None => 0 }"
  observe ("match " ++ bad ++ " { Ok(_) => false, Err(e) => " ++
    call "e.kind" [] ++ " == ErrorKind::InvalidInput }") ++
    observe ("match " ++ write ++ " { Err(e) => " ++ code ++ ", Ok(_) => 0 }") ++
    observe ("match " ++ call "File::open" [odd] ++
      " { Ok(_) => " ++ read ++ " == " ++ bytes [0,255] ++ ", Err(_) => false }")

@[test ignore "requires the pinned Rust toolchain"]
def unix_files_follow_host_path_rules_without_lossy_conversion : IO Unit := do
  prepareStdlibPackage
  let s ← Scratch.empty "unix file"
  let exec ← compile s (program unixOperations unixImports) true
  let rust ← reference s unixOperations unixImports
  let observed ← trace exec "a".toUTF8
  expect! observed == (← trace rust "a".toUTF8)
  expect! observed.events.startsWith "true\n"
  if !System.Platform.isOSX then expect! observed.events == "true\n0\ntrue\n"

@[test] def create_new_selects_one_winner_and_allows_readback : IO Unit := do
  let s ← Scratch.empty "exclusive create"
  let exe ← compile s (program r#"
    let winner = match File::create_new("new") {
        Ok(created) => {
            let mut f = created;
            f.write_all(&[0,255])?;
            f.rewind()?;
            let mut buf = Vec::new();
            let n = f.read_to_end(&mut buf)?;
            n == 2 && buf == &[0,255]
        },
        Err(e) => {
            if e.kind() != ErrorKind::AlreadyExists { Err(e)?; }
            false
        }
    };
    println!("{winner}");"#)
  let shell := (Command.new "sh").within s.path
  let cmd := "for n in 1 2 3 4 5 6 7 8; do \"$1\" & done; wait"
  let out ← (shell.args #["-c",cmd,"competing-opens",exe.toString]).output (some 20)
  success out
  let rows := out.out.splitOn "\n"
  expect! rows.count "true" == 1 && rows.count "false" == 7, out.out
  expect! (← IO.FS.readBinFile (s.path / "new")) == ByteArray.mk #[0,255]

@[test] def host_layout_matches_the_generated_file_calls : IO Unit := do
  success (← ((Command.new "cc").args #["-std=c11","-fsyntax-only","tests/fixtures/file-io/abi.c"]).output)

@[test] def direct_temporary_receivers_and_multi_byte_lines_work_across_refills : IO Unit := do
  let data := "Aあ\r\nβ\nlast".toUTF8
  checkData r#"
    let mut r = BufReader::with_capacity(1,File::open("data")?);
    let mut s = String::new();
    let a = r.read_line(&mut s)?;
    let b = r.read_line(&mut s)?;
    let c = r.read_line(&mut s)?;
    let d = r.read_line(&mut s)?;
    println!("{a} {b} {c} {d}");
    let mut v = Vec::with_capacity(2);
    let n = File::open("data")?.read_to_end(&mut v)?;
    let same = s.as_bytes() == v.as_slice();
    println!("{n} {same}");
    File::create("data")?.write_all(&v)?;"#
    "6 3 4 0\n13 true\n" data data

end Vastitas.Test.FileIO
