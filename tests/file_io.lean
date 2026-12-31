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

@[test] def wrapped_owners_and_deferred_callbacks_keep_their_file_authority : IO Unit := do
  let s ← Scratch.empty "file effects through bind"
  let source := uses "monad" ++ r#"
use monad::error::exit_status;
fn acquire() -> Result<File, IOError> !{io.fs} { File::create("data") }
fn emit_bytes(item: Result<File, IOError>) -> Result<Int, IOError> !{io.file(item)} {
    let mut f = item?;
    f.write_all(&[65,0,255])?;
    Ok(0)
}
pub fn defer_write(item: Result<File, IOError>) -> StdIO<Int> !{io.file(item), result(io.file)} {
    bind(StdIO::from_fn(emit_bytes, item), exit_status)
}
pub fn relay(action: StdIO<Int>) -> StdIO<Int> !{result(effects(action))} { action }
pub fn plan() -> StdIO<Int> !{result(io.fs, io.file)} {
    relay(bind(StdIO::from_fn(acquire), defer_write))
}
fn forward(n: Int) -> StdIO<Int> { plan() }
pub fn start() -> StdIO<Int> !{result(io.file, io.fs)} { bind(pure(0), forward) }
fn main() -> StdIO<Int> { start() }
"#
  let exe ← compile s source
  let result ← trace exe "previous".toUTF8
  expect! result == ⟨"", ⟨#[65,0,255]⟩⟩
  let compiler ← s.cli
  for bad in #[
      source.replace "!{io.file(item)}" "",
      source.replace "!{io.file(item)}" "!{io.fs}",
      source.replace "result(io.file)" "result()",
      source.replace "result(io.file)" "result(io.file, io.file)",
      source.replace "result(io.fs, io.file)" "result(io.fs)",
      source.replace "result(io.fs, io.file)" "result(io.file)",
      source.replace "result(io.file, io.fs)" "result(io.fs)",
      source.replace "effects(action)" "io.stdin, io.stdout, io.stderr, io.fs",
      source ++ "fn hidden(opt: Option<File>) -> Unit {}",
      source ++ "fn hidden(opt: Option<Result<File, IOError>>) -> Unit {}",
      source ++ "use monad::io::IntoInnerError; " ++
        "fn hidden(e: IntoInnerError<BufWriter<File>>) -> Unit { let w = e.into_inner(); }"] do
    let src ← s.write "bad.vast" bad
    let args := #[src.toString, "--dep", s!"monad={(← root) / "monad"}"]
    for flags in #[#["check"], #["check","--native"]] do
      discard <| expectCode (← (compiler.args (flags ++ args)).output) "E_EFFECT"

@[test] def a_writer_view_keeps_its_origin_through_a_public_helper : IO Unit := do
  let view := r#"
pub fn pending(w: &mut BufWriter<File>) -> &[U8] !{io.file(w), borrow(w)} {
    w.buffer()
}"#
  let setup := r#"
    let mut w = BufWriter::with_capacity(8, File::create("data")?);
    w.write_all(&[1,2,3])?;
    let data = pending(&mut w);"#
  checkData (setup ++ " println!(\"{}\", data.len()); w.flush()?;")
    "3\n" .empty ⟨#[1,2,3]⟩ view
  let s ← Scratch.empty "writer borrow"
  let src ← s.write "bad.vast" (program (setup ++ " w.flush()?; let _ = data.len();") view)
  let args := #["check",src.toString,"--dep",s!"monad={(← root) / "monad"}"]
  discard <| expectCode (← ((← s.cli).args args).output) "E_BORROW"

/-- #1317 and #1318. A message names the value that moves on one path only,
the types of a comparison, and the borrow that a byte range needs. -/
@[test] def messages_name_the_moved_value_the_compared_types_and_the_missing_borrow : IO Unit := do
  prepareStdlibPackage
  let s ← Scratch.empty "byte and move messages"
  let compiler ← s.cli
  let bytes := "let v: Vec<U8> = [1, 2]; "
  let opened := "let f = File::open(\"data\")?; "
  for (body, code, parts) in #[
      (bytes ++ "if v.len() > 1 { let u = v; }", "E_MOVE", ["`v`", "Vec<U8>", "kept here"]),
      (bytes ++ "if v.len() > 1 { } else { let u = v; }", "E_MOVE", ["`v`", "moved here"]),
      (bytes ++ "match v.get(0) { Some(_) => { let u = v; }, None => () };", "E_MOVE", ["`v`", "kept here"]),
      (bytes ++ "for i in 0..2 { let u = v; }", "E_MOVE", ["`v`", "every path"]),
      (opened ++ "if true { let g = f; }", "E_MOVE", ["`f`", "File"]),
      (opened ++ "let r = BufReader::new(f); if true { let q = r; }", "E_MOVE", ["`r`", "BufReader<File>"]),
      ("let r = File::open(\"data\"); if true { let f = r?; }", "E_MOVE",
        ["Result and StdIO", "`r`"]),
      (bytes ++ "let n = v[1..].len();", "E_BORROW", ["`&v[1..]`"]),
      (bytes ++ "let same = v == [1, 2];", "E_TYPE", ["Vec<U8>", "Vec<Int>"]),
      ("let p = Path::new(\"a\"); let same = p == \"a\";", "E_TYPE", ["&Path", "String"]),
      ("let n: Nat = 1; let k = 2; let same = n == k;", "E_TYPE", ["Nat", "Int"])] do
    let file ← s.write "bad.vast" ("use std::path::Path;\n" ++ program body)
    let args := #[file.toString, "--dep", s!"monad={(← root) / "monad"}",
      "--dep", s!"std={(← root) / "stdlib"}"]
    for flags in #[#["check"], #["check","--native"]] do
      let message ← expectCode (← (compiler.args (flags ++ args)).output) code
      for part in parts do
        expect! message.contains part, s!"expected {part} in {message}"
      expect! !message.contains "@subBytes"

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

/-- Reuse both the checked program object and the production runtime. Only the
symbols `names` of that runtime are interposed, by functions of `fixture`. -/
private def interposed (s : Scratch) (source fixture : String) (names : Array String) : IO FilePath := do
  let repo ← root
  let wrapper ← s.write "observe" ("#!/bin/sh\nset -eu\n" ++
    "for arg do case \"$arg\" in */runtime.o) d=$(dirname \"$arg\")\n" ++
    "cp \"$d/runtime.ll\" \"$d/program.o\" \"$OBSERVE/\" ;; esac; done\nexec cc \"$@\"\n")
  chmod wrapper "700"
  let build := (← cli).args #["build", source, "--dep", "monad=./monad",
    "--native-cc",wrapper.toString,"-o",(s.path / "probe").toString]
  success (← ((build.within repo).env "OBSERVE" s.path).output)
  let runtime := s.path / "runtime.ll"
  let mut ir ← read runtime
  for name in names do
    expect! ir.contains s!"@{name}("
    ir := ir.replace s!"@{name}(" s!"@fixture_{name}("
  IO.FS.writeFile runtime ir
  let obj := s.path / "faults.o"
  let exe := s.path / "faults"
  success (← (((Command.new "cc").within repo).args #["-std=c11","-O2","-Wall","-Wextra","-Werror",
    "-c",s!"tests/fixtures/file-io/{fixture}","-o",obj.toString]).output)
  success (← (((Command.new "leanc").within repo).args #["-O2",obj.toString,
    (s.path / "program.o").toString,runtime.toString,"-o",exe.toString]).output)
  return exe

/-- The lines before a failed allocation reach a redirected stdout, and the
reason reaches stderr, for each kind of owner (#1303). -/
@[test] def a_failed_allocation_keeps_the_output_and_names_the_cause : IO Unit := do
  let s ← Scratch.empty "memory faults"
  let source ← s.write "memory.vast" r#"
use monad::io::println;
use monad::error::exit_status;
fn run(input: &mut StdIn, out: &mut StdOut) -> Result<Int, IOError> !{io.stdin(input), io.stdout(out)} {
    println!("first line");
    let kind = read::<Int>(&mut input)?;
    if kind == 1 {
        let bytes: Vec<U8> = Vec::with_capacity(100000);
        println!("{}", bytes.len());
    } else if kind == 2 {
        let values = read_vec::<Int>(&mut input, 100000)?;
        println!("{}", values.len());
    } else {
        let token = read_token(&mut input)?;
        println!("{}", token);
    }
    Ok(0)
}
fn main() -> StdIO<Int> { bind(StdIO::from_fn(run), exit_status) }
"#
  let exe ← interposed s source.toString "memory.c" #["mi_malloc"]
  let stderr := "E_RUNTIME_MEMORY: no memory for a vector or a string\n"
  for input in #["1", "2 7", "3 " ++ "".pushn 'x' 30000] do
    expect! (← ran (← ((Command.new exe).stdin input.toUTF8).output)) ==
      {status := 1, stdout := "first line\n", stderr}
  expect! (← ran (← ((Command.new exe).stdin "3 short".toUTF8).output)) ==
    {status := 0, stdout := "first line\nshort\n"}

@[test] def host_faults_preserve_progress_handles_and_recoverable_writers : IO Unit := do
  let s ← Scratch.empty "file faults"
  let exe ← interposed s "tests/fixtures/file-io/faults.vast" "faults.c" #["open","close","read","write"]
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
  let first := path [108,105,98,45,255]
  let second := path [108,105,98,45,254]
  let write := fun name value => call "fs::write" [name,bytes [0,value]]
  let check := fun name value => observe ("match " ++ call "File::open" [name] ++
    " { Ok(_) => " ++ call "fs::read" [name] ++ "? == " ++ bytes [0,value] ++ ", Err(_) => false }")
  let code := "match " ++ call "e.raw_os_error" [] ++ " { Some(n) => n, None => 0 }"
  observe ("match " ++ bad ++ " { Ok(_) => false, Err(e) => " ++
    call "e.kind" [] ++ " == ErrorKind::InvalidInput }") ++
    observe ("match " ++ write first 255 ++ " { Err(e) => " ++ code ++ ", Ok(_) => 0 }") ++
    observe ("match " ++ write second 254 ++ " { Err(e) => " ++ code ++ ", Ok(_) => 0 }") ++
    check first 255 ++ check second 254

@[test ignore "requires the pinned Rust toolchain"]
def unix_files_follow_host_path_rules_without_lossy_conversion : IO Unit := do
  prepareStdlibPackage
  let s ← Scratch.empty "unix file"
  let exec ← compile s (program unixOperations unixImports) true
  let rust ← reference s unixOperations unixImports
  let observed ← trace exec "a".toUTF8
  expect! observed == (← trace rust "a".toUTF8)
  expect! observed.events.startsWith "true\n"
  if !System.Platform.isOSX then expect! observed.events == "true\n0\n0\ntrue\ntrue\n"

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

/-- Exercise all six open flags against both an absent and an existing
entry. Compare outcomes and file contents without inspecting OS flag bits. -/
private def openMatrix (existing : Bool) : String := Id.run do
  let names := #["read","write","append","truncate","create","create_new"]
  let mut out := ""
  for bits in [:64] do
    let path := reprStr ("choice" ++ toString bits)
    if existing then out := out ++ statement "" (call "fs::write" [path,"&[65]"] ++ "?")
    let mut builder := call "OpenOptions::new" []
    for flag in names, j in [:names.size] do
      if bits.testBit j then builder := call (builder ++ "." ++ flag) ["true"]
    let request := call (builder ++ ".open") [path]
    let error := "match " ++ call "e.kind" [] ++
      " { ErrorKind::InvalidInput => 1, ErrorKind::AlreadyExists => 2, ErrorKind::NotFound => 3, _ => 4 }"
    out := out ++ observe ("match " ++ request ++ " { Ok(_) => 0, Err(e) => " ++ error ++ " }")
    let after := call "fs::read" [path]
    out := out ++ observe ("match " ++ after ++ " { Ok(b) => " ++ call "b.len" [] ++ ", Err(_) => 2 }")
  return out

private def compareWithRust (scriptBody : String) (values : Array ByteArray)
    (place : String := by exact here%) : IO Unit := do
  let s ← Scratch.empty "differential file IO"
  let actual ← compile s (program scriptBody)
  let rust ← reference s scriptBody
  for input in values do
    let observed ← trace actual input
    let expected ← trace rust input
    unless observed == expected do
      Harness.fail place s!"{input.size} input bytes\nRust {repr expected}\nVastitas {repr observed}"

@[test ignore "requires the pinned Rust toolchain"]
def every_open_options_combination_has_the_same_effect_as_rust : IO Unit := do
  for existing in #[false,true] do compareWithRust (openMatrix existing) #[.empty]

private def probeKind (operation kind : String) :=
  observe ("match " ++ operation ++ " { Ok(_) => 0, Err(e) => if " ++
    call "e.kind" [] ++ " == ErrorKind::" ++ kind ++ " { 1 } else { 2 } }")

/-- Use only guaranteed observations. A short read and the amount of
read-ahead are not specified. Rewind after any failed exact read. -/
private def readOperations (cap : Nat) :=
  let source := call "File::open" ["\"data\""] ++ "?"
  let ctor := call "BufReader::with_capacity" [toString cap,source]
  let seek := fun pos => call "r.seek" [pos] ++ "?"
  let read := fun fnName => call ("r." ++ fnName)
  let vector := call "Vec::new" []
  let string := call "String::new" []
  let line := call "r.read_line" ["&mut line"]
  let exact := call "raw.read_exact" ["&mut part"]
  let empty := call "r.fill_buf" [] ++ "?.len() == 0"
  statement "mut r" ctor ++
    statement "empty" empty ++ observe "empty" ++
    "if !empty { " ++ statement "" (call "r.consume" ["1"]) ++ " }\n" ++
    observe (read "stream_position" [] ++ "?") ++
    observe (seek (call "SeekFrom::Current" ["0"])) ++
    statement "mut tail" vector ++
    observe (read "read_until" ["10","&mut tail"] ++ "?") ++
    observe (call "tail.len" []) ++
    statement "" (read "rewind" [] ++ "?") ++
    statement "mut line" string ++ probeKind line "InvalidData" ++
    observe (call (call "line.as_bytes" [] ++ ".len") []) ++
    statement "" (read "rewind" [] ++ "?") ++
    statement "mut text" string ++ probeKind (read "read_to_string" ["&mut text"]) "InvalidData" ++
    observe (call (call "text.as_bytes" [] ++ ".len") []) ++
    probeKind (call "fs::read_to_string" ["\"data\""]) "InvalidData" ++
    observe (seek (call "SeekFrom::End" ["0"])) ++
    probeKind (call "r.seek" [call "SeekFrom::Start" ["18446744073709551615"]]) "InvalidInput" ++
    statement "" (read "rewind" [] ++ "?") ++
    statement "mut raw" (read "into_inner" []) ++ statement "mut part" "[0; 4]" ++
    probeKind exact "UnexpectedEof" ++ statement "" (call "raw.rewind" [] ++ "?") ++
    statement "mut all" vector ++ observe (call "raw.read_to_end" ["&mut all"] ++ "?") ++
    statement "mut w" (call "BufWriter::with_capacity" [toString cap,call "File::create" ["\"data\""] ++ "?"]) ++
    statement "" (call "w.write_all" ["&all"] ++ "?") ++
    observe (call "w.seek" [call "SeekFrom::Start" ["0"]] ++ "?") ++
    statement "" (call "w.write_all" ["&[33]"] ++ "?") ++
    statement "mut inner" (call "w.into_inner" [] ++ "?") ++
    observe (call "inner.stream_position" [] ++ "?") ++ statement "" (call "inner.flush" [] ++ "?")

@[test ignore "requires the pinned Rust toolchain"]
def reads_seeks_utf8_and_writer_recovery_agree_with_rust : IO Unit := do
  let cases := inputs ++ #["a\n".toUTF8,"a\r\nb".toUTF8,"あβ\n🍐".toUTF8,
    ⟨#[0,255,10]⟩,⟨#[97,10,0xe3,0x81]⟩,⟨#[0xe0,0x80,0x80]⟩]
  for cap in #[1,4,65536] do compareWithRust (readOperations cap) cases

/-- macOS rejects one transfer above INT_MAX bytes. Only the reserved space
is that large here, so the test touches neither the memory nor the disk. -/
@[test] def a_request_above_the_host_transfer_limit_still_reads : IO Unit := do
  checkData r#"
    let mut v = Vec::with_capacity(2147483648);
    let n = File::open("data")?.read_to_end(&mut v)?;
    println!("{n} {}", v == &[97,98,99]);"#
    "3 true\n" "abc".toUTF8 "abc".toUTF8

/-- The lines before an invalid range or size reach a redirected stdout, and
the reason reaches stderr. -/
@[test] def an_invalid_range_or_size_keeps_the_output_and_names_the_cause : IO Unit := do
  let range := "E_RUNTIME_RANGE: byte slice range is out of bounds\n"
  let extent := "E_RUNTIME_EXTENT: vector size is out of range\n"
  for (body, stderr) in #[
      ("let s = &v[1..n];", range), ("let s = &v[n..];", range), ("let s = &v[2..1];", range),
      ("let s = &mut v[..n];", range), ("let s = &v[(0-1)..];", range),
      ("let w: Vec<U8> = [0; 0-n];", extent)] do
    let s ← Scratch.empty "invalid byte range"
    let exe ← compile s (program (s!"let mut v: Vec<U8> = [7,8,9]; let n = 4;
      println!(\"first line\"); {body} println!(\"unreachable\");"))
    expect! (← ran (← (Command.new exe).output)) == {status := 1, stdout := "first line\n", stderr}

@[test] def a_mutable_slice_can_be_reborrowed_and_returned_to_its_owner : IO Unit := do
  let bytes := "abcdefghi".toUTF8
  checkData r#"
    let mut f = File::open("data")?;
    let mut data: Vec<U8> = [0; 3];
    let dst = &mut data;
    refill(&mut f, dst)?;
    let again = &mut dst[0..1];
    f.read_exact(again)?;
    f.read_exact(&mut dst[1..3])?;
    println!("{} {}", dst.len(), data == &[103,104,105]);"#
    "3 true\n" bytes bytes r#"
fn refill(f: &mut File, dst: &mut [U8]) -> Result<Unit, IOError>
    !{io.file(f), mutation::write(dst)} {
    for i in 0..2 {
        if i == 0 { f.read_exact(&mut dst[..])?; }
        else { f.read_exact(dst)?; }
    }
    let _ = dst.len();
    Ok(())
}"#

/-- #1312. Helpers that read a mutable slice or pass it on, and helpers that
write through it. `fill` and `fill_vec` declare the write. -/
private def sliceHelpers := r#"
fn leaf(v: &mut [U8]) -> USize { v.len() }
fn forward(v: &mut [U8]) -> USize { leaf(v) }
fn nested(v: &mut [U8]) -> Int {
    let tail = &mut v[1..];
    int(forward(tail)) + int(leaf(&mut v[..1]))
}
fn vec_leaf(v: &mut Vec<U8>) -> USize { v.len() }
fn vec_forward(v: &mut Vec<U8>) -> USize { vec_leaf(v) }
fn fill(f: &mut File, v: &mut [U8]) -> Result<Unit, IOError> !{io.file(f), mutation::write(v)} {
    f.read_exact(v)
}
fn fill_vec(f: &mut File, v: &mut Vec<U8>) -> Result<USize, IOError> !{io.file(f), mutation::write(v)} {
    f.read_to_end(v)
}
"#

@[test] def a_caller_needs_a_write_effect_only_for_a_callee_that_writes : IO Unit := do
  let bytes := "abc".toUTF8
  checkData r#"
    let mut f = File::open("data")?;
    let mut v: Vec<U8> = [0; 3];
    through(&mut f, &mut v)?;
    let direct = int(forward(&mut v));
    let inner = nested(&mut v);
    let control = int(vec_forward(&mut v));
    println!("{direct} {inner} {control} {}", v == &[97,98,99]);"#
    "3 3 3 true\n" bytes bytes (sliceHelpers ++ r#"
fn through(f: &mut File, v: &mut [U8]) -> Result<Unit, IOError> !{io.file(f), mutation::write(v)} {
    fill(f, &mut v[..])
}"#)
  let s ← Scratch.empty "write effects of forwarded slices"
  let compiler ← s.cli
  let io := "-> Result<Unit, IOError> !{io.file(f)}"
  let bad := #[
    -- A callee that writes declares it.
    "fn bad(f: &mut File, v: &mut [U8]) " ++ io ++ " { f.read_exact(v) }",
    -- A caller of a writing callee declares it too, directly and through a reborrow.
    "fn bad(f: &mut File, v: &mut [U8]) " ++ io ++ " { fill(f, v) }",
    "fn bad(f: &mut File, v: &mut [U8]) " ++ io ++ " { fill(f, &mut v[1..]) }",
    "fn bad(f: &mut File, v: &mut [U8]) " ++ io ++ " { let part = &mut v[1..]; fill(f, part) }",
    -- The same holds for a vector, as a slice and as a vector.
    "fn bad(f: &mut File, v: &mut Vec<U8>) " ++ io ++ " { fill(f, &mut v) }",
    "fn bad(f: &mut File, v: &mut Vec<U8>) " ++ io ++ " { let _ = fill_vec(f, v)?; Ok(()) }"]
  for helper in bad do
    let src ← s.write "effect.vast" (program "" (sliceHelpers ++ helper))
    let args := #[src.toString, "--dep", s!"monad={(← root) / "monad"}"]
    for flags in #[#["check"], #["check","--native"]] do
      let message ← expectCode (← (compiler.args (flags ++ args)).output) "E_EFFECT"
      expect! message.contains "mutation::write"

@[test] def propagation_converts_a_writers_error_after_binding_or_forwarding : IO Unit := do
  checkData r#"
    let mut w = BufWriter::new(File::create("data")?);
    w.write_all(&[65])?;
    let pending = w.into_inner();
    let f: File = pending?;
    let mut next = BufWriter::new(f);
    next.write_all(&[66])?;
    let mut raw: File = finish(next)?;
    println!("{}", raw.stream_position()?);"#
    "2\n" .empty "AB".toUTF8 r#"
use monad::io::IntoInnerError;
fn finish(w: BufWriter<File>) -> Result<File, IntoInnerError<BufWriter<File>>> !{io.file(w)} {
    let result = w.into_inner();
    let file: File = result?;
    Ok(file)
}"#

@[test] def mutable_destinations_never_grant_a_second_owner_or_a_stale_alias : IO Unit := do
  let s ← Scratch.empty "reborrow rejection"
  let compiler ← s.cli
  let bad := #[
    "fn move_out(dst: &mut Vec<U8>) -> Vec<U8> { dst }",
    "fn leak(dst: &mut Vec<U8>) -> Unit { let mut alias = dst; }",
    "fn old(p: &mut [U8]) -> Unit { let q = &mut p[..]; let _ = p.len(); let _ = q.len(); }",
    "fn old(p: &mut [U8]) -> Unit { let q = &mut p[..]; let v = &q; let _ = &mut p; let _ = v; }",
    "fn old(p: &mut [U8]) -> Unit { let q = &mut p; if true { let _ = &mut p; } let _ = q; }",
    "fn two(a: &mut [U8], b: &mut [U8]) -> Unit {} " ++
      "fn alias(p: &mut [U8]) -> Unit !{mutation::write(p)} { two(&mut p[..], p); }",
    -- Without a write effect the two views of one owner still overlap.
    "fn two(a: &mut [U8], b: &mut [U8]) -> Unit {} " ++
      "fn alias(p: &mut [U8]) -> Unit { two(&mut p[..], p); }",
    "fn size(a: &mut [U8]) -> USize { a.len() } " ++
      "fn stale(p: &mut [U8]) -> Unit { let q = &mut p[..]; let _ = size(p); let _ = q.len(); }",
    "fn old(f: &mut File, p: &mut [U8]) -> Result<Unit, IOError> !{io.file(f), mutation::write(p)} " ++
      "{ let q = &p; f.read_exact({p})?; let _ = q; Ok(()) }"]
  for helper in bad do
    let src ← s.write "alias.vast" (program "" helper)
    let args := #[src.toString, "--dep", s!"monad={(← root) / "monad"}"]
    for flags in #[#["check"], #["check","--native"]] do
      discard <| expectCode (← (compiler.args (flags ++ args)).output) "E_BORROW"

/-- Use the stable names, collapsing any private or future classification
to the wildcard. The OS number itself must round-trip even in that case. -/
private def kindMatch (intTy : String) : String := Id.run do
  let kinds := #[
    "NotFound", "PermissionDenied", "ConnectionRefused", "ConnectionReset",
    "HostUnreachable", "NetworkUnreachable", "ConnectionAborted", "NotConnected",
    "AddrInUse", "AddrNotAvailable", "NetworkDown", "BrokenPipe",
    "AlreadyExists", "WouldBlock", "NotADirectory", "IsADirectory",
    "DirectoryNotEmpty", "ReadOnlyFilesystem", "StaleNetworkFileHandle", "InvalidInput",
    "InvalidData", "TimedOut", "WriteZero", "StorageFull",
    "NotSeekable", "QuotaExceeded", "FileTooLarge", "ResourceBusy",
    "ExecutableFileBusy", "Deadlock", "CrossesDevices", "TooManyLinks",
    "InvalidFilename", "ArgumentListTooLong", "Interrupted", "Unsupported",
    "UnexpectedEof", "OutOfMemory", "Other"]
  let mut arms := ""
  for kind in kinds, i in [:kinds.size] do
    arms := arms ++ "ErrorKind::" ++ kind ++ " => " ++ toString i ++ ",\n"
  return "fn " ++ call "classify" ["kind: ErrorKind"] ++ " -> " ++ intTy ++
    " { match kind {\n" ++ arms ++ "_ => -1 } }\n"

/-- #1313. Darwin has two numbers for an unsupported operation, ENOTSUP (45)
and EOPNOTSUPP (102), and ENOSYS is 78. Linux has 95 for both, and ENOSYS is
38. Each number keeps its own value in `raw_os_error`. -/
@[test] def every_host_number_of_an_unsupported_operation_has_that_kind : IO Unit := do
  let unsupported := if System.Platform.isOSX then [45, 102, 78] else [95, 38]
  let codes := [45, 102, 95, 78, 38]
  let line := fun (code : Nat) =>
    let e := s!"IOError::from_raw_os_error({code})"
    s!"    println!(\"\{} \{}\", {e}.kind() == ErrorKind::Unsupported, " ++
      s!"match {e}.raw_os_error() \{ Some(n) => int(n), None => -1 });\n"
  let expected := String.join (codes.map fun code => s!"{unsupported.contains code} {code}\n")
  checkData (String.join (codes.map line)) expected .empty .empty

@[test ignore "requires the pinned Rust toolchain"]
def os_errors_keep_their_numbers_and_match_stable_rust_kinds : IO Unit := do
  let s ← Scratch.empty "host error kinds"
  let mut scriptBody := ""
  for code in (Array.range 136).map toString ++ #["-1", "-2147483648", "2147483647"] do
    let e := call "IOError::from_raw_os_error" [code]
    let raw := "match " ++ call (e ++ ".raw_os_error") [] ++ " { Some(n) => n, None => -2 }"
    scriptBody := scriptBody ++ observe raw ++ observe (call "classify" [call (e ++ ".kind") []])
  let actual ← compile s (program scriptBody (kindMatch "Int"))
  let rust ← reference s scriptBody ("use std::io::Error as IOError;\n" ++ kindMatch "i32")
  let lhs := (← trace actual .empty).events.splitOn "\n"
  let rhs := (← trace rust .empty).events.splitOn "\n"
  expect! lhs.length == rhs.length
  for v in lhs, r in rhs, i in [:lhs.length] do
    -- #1313. Rust 1.100 names Darwin ENOTSUP (45) Unsupported, as this runtime
    -- does. Rust 1.99.1, the pin, gives it no stable name. Accept both
    -- answers of the reference for this one number until the pin moves.
    if System.Platform.isOSX && i == 2 * 45 + 1 then
      expect! v == "35" && (r == "35" || r == "-1"), s!"Darwin ENOTSUP: Vastitas {v}, Rust {r}"
      continue
    expect! v == r, s!"entry {i/2}, field {i%2}: Vastitas {v}, Rust {r}"

@[test] def a_direct_read_expires_the_consumed_prefix_for_relative_seeks : IO Unit := do
  let bytes := "abcdef".toUTF8
  checkData r#"
    let mut r = BufReader::with_capacity(2, File::open("data")?);
    let mut b: Vec<U8> = [0; 2];
    let _ = r.fill_buf()?;
    r.consume(2);
    r.read_exact(&mut b)?;
    r.seek_relative(-1)?;
    r.read_exact(&mut b)?;
    println!("{} {}", b == &[100,101], r.stream_position()?);
    let mut w = BufWriter::new(File::create("data")?);
    w.write_all(&[97,98])?;
    let invalid = match w.seek(SeekFrom::Start(18446744073709551615)) {
        Ok(_) => false, Err(e) => e.kind() == ErrorKind::InvalidInput
    };
    println!("{} {}", invalid, fs::read("data")? == &[97,98]);"#
    "true 5\ntrue true\n" bytes "ab".toUTF8

@[test] def empty_path_owners_become_empty_vectors_and_paths_move_by_value : IO Unit := do
  prepareStdlibPackage
  let s ← Scratch.empty "owned paths"
  let src := program r#"
    let path = PathBuf::from("data");
    let mut f = File::open(&path)?;
    let b = fs::read(&path)?;
    let mut a = OsString::new().into_vec();
    let mut c = PathBuf::new().into_os_string().into_vec();
    let n = f.read_to_end(&mut a)?;
    f.rewind()?;
    let m = f.read_to_end(&mut c)?;
    println!("{n} {} {m} {}", a == b, c == b);
    fs::write(path, &b)?;"# r#"
use std::ffi::OsString;
use std::os::unix::ffi::OsStringExt;
use std::path::PathBuf;
"#
  let bin ← compile s src true
  let input : ByteArray := ⟨#[0,255,65]⟩
  expect! (← trace bin input) == ⟨"3 true 3 true\n", input⟩
  let compiler ← s.cli
  for bad in #[src.replace "open(&path)" "open(path)", src.replace "read(&path)" "read(path)",
      src.replace "write(path, &b)?;" "write(path, &b)?; let _ = path;",
      (src.replace "PathBuf::from" "OsString::from").replace "open(&path)" "open(path)"] do
    let file ← s.write "bad.vast" bad
    let args := #["check", file.toString, "--dep", s!"monad={(← root) / "monad"}",
      "--dep", s!"std={(← root) / "stdlib"}"]
    discard <| expectCode (← (compiler.args args).output) "E_MOVE"

@[test] def loans_end_on_the_last_use_before_a_range : IO Unit := do
  let text := "ab".toUTF8
  checkData r#"
    let mut f = File::open("data")?;
    let mut buf: Vec<U8> = [0];
    let before = &buf;
    println!("{}", before.len());
    for i in 0..2 { f.read_exact(&mut buf)?; }
    println!("{}", buf == &[98]);"#
    "1\ntrue\n" text text

@[test] def a_borrowed_cause_or_builder_cannot_survive_an_incompatible_access : IO Unit := do
  let s ← Scratch.empty "borrowed cause and options"
  let compiler ← s.cli
  let options := "let mut o = OpenOptions::new(); o.read(true); "
  let writer := "let w = BufWriter::new(File::create(\"data\")?); "
  let loop := "let mut f = File::open(\"data\")?; let mut v: Vec<U8> = [0]; let old = &v; "
  for body in #[
      options ++ "let f = o.open({ o.write(true); \"data\" })?;",
      options ++ "let f = o.read(true).open({ let moved = o; \"data\" })?;",
      writer ++ "match w.into_inner() { Ok(_) => (), Err(e) => { let cause = e.error(); " ++
        "let recovered = e.into_inner(); let _ = cause.kind(); } };",
      writer ++ "match w.into_inner() { Ok(_) => (), Err(e) => { let cause = e.error(); " ++
        "let err = IOError::from(e); let _ = cause.raw_os_error(); } };",
      loop ++ "let b = v.get({ f.read_exact(&mut v)?; 0 });",
      loop ++ "let mut text = \"old\"; let b = text.is_boundary({ let n = f.read_to_string(&mut text)?; 0 });",
      loop ++ "for i in 0..2 { let _ = old.len(); f.read_exact(&mut v)?; }",
      loop ++ "for i in 0..2 { f.read_exact(&mut v)?; } let _ = old.len();",
      loop ++ "for i in 0..2 { if i == 0 { f.read_exact(&mut v)?; continue; } let _ = old.len(); }"] do
    let file ← s.write "bad.vast" (program body)
    let args := #["check",file.toString,"--dep",s!"monad={(← root) / "monad"}"]
    discard <| expectCode (← (compiler.args args).output) "E_BORROW"

@[test] def only_representable_host_codes_can_be_viewed_as_i32 : IO Unit := do
  checkData r#"
    let limit = IOError::ReadFault(2147483647);
    let large = IOError::WriteFault(2147483648);
    let huge = IOError::ReadFault(18446744073709551616);
    let fallback = IOError::from(ErrorKind::InvalidData);
    println!("{} {} {} {}", code(&limit), code(&large), code(&huge), code(&fallback));"#
    "2147483647 -1 -1 -1\n" .empty .empty r#"
fn code(e: &IOError) -> Int {
    match e.raw_os_error() { Some(n) => int(n), None => -1 }
}"#

@[test] def pipes_with_no_size_hint_and_unread_prefixes_copy_to_eof : IO Unit := do
  let s ← Scratch.empty "streaming file"
  let exe ← compile s (program r#"
    let whole = fs::read("whole")?;
    fs::write("bytes", &whole)?;
    let mut src = BufReader::with_capacity(65536, File::open("stream")?);
    let mut dst = BufWriter::with_capacity(0, File::create("result")?);
    let pipe = match src.stream_position() {
        Err(e) => e.kind() == ErrorKind::NotSeekable, Ok(_) => false
    };
    let _ = src.fill_buf()?;
    let count = io::copy(&mut src, &mut dst)?;
    dst.flush()?;
    println!("{pipe} {} {count}", whole.len());"#)
  let feed := "from pathlib import Path\n" ++
    "data = Path('input').read_bytes()\n" ++
    "for name in ['whole','stream']:\n" ++
    "    with open(name,'wb') as stream: stream.write(data)\n"
  for n in #[0,131073] do
    let dir ← Scratch.empty "fifo transfer"
    fifo (dir.path / "whole")
    fifo (dir.path / "stream")
    let bytes := ByteArray.mk ((Array.range n).map fun i => (i+i/4096).toUInt8)
    IO.FS.writeBinFile (dir.path / "input") bytes
    let writer ← (((Command.new "python3").within dir.path).args #["-c",feed]).start
    let out ← ((Command.new exe).within dir.path).output (some 15)
    let sent ← writer.finish 5000 "FIFO input writer did not finish"
    success out
    success sent
    expect! out.out == s!"true {n} {n}\n"
    for name in #["bytes","result"] do expect! (← IO.FS.readBinFile (dir.path / name)) == bytes

/-- Exercise errors from the actual host, including a pending write that
fails only when the writer gives its file back. Compare the OS number
through the public method in each language. -/
private def accessFailures :=
  let path := "\"data\""
  let number := fun err => "match " ++ call (err ++ ".raw_os_error") [] ++
    " { Some(n) => n, None => -1 }"
  let failure := fun op => observe ("match " ++ op ++ " { Err(e) => " ++ number "e" ++ ", Ok(_) => 0 }")
  let readOnly := call "File::open" [path] ++ "?"
  let writeOnly := call (call (call "OpenOptions::new" [] ++ ".write") ["true"] ++ ".open") [path] ++ "?"
  let recovery := statement "cause" (number (call "e.error" [])) ++
    statement "recovered" (call "e.into_inner" []) ++
    "if " ++ call "recovered.buffer" [] ++ " == &[65,66] { cause } else { -2 }"
  probeKind (call "fs::read" ["\"data/child\""]) "NotADirectory" ++
    probeKind (call "fs::write" ["\".\"", "&[65]"]) "IsADirectory" ++
    failure (call "File::open" ["\"absent\""]) ++
    failure (call "File::create_new" [path]) ++
    statement "mut r" readOnly ++ failure (call "r.write" ["&[65]"]) ++
    statement "mut w" writeOnly ++ statement "mut buf" "[0; 2]" ++ failure (call "w.read" ["&mut buf"]) ++
    statement "mut pending" (call "BufWriter::with_capacity" ["8",readOnly]) ++
    statement "" (call "pending.write_all" ["&[65,66]"] ++ "?") ++
    observe ("match " ++ call "pending.into_inner" [] ++ " { Err(e) => { " ++ recovery ++ " }, Ok(_) => 0 }")

@[test ignore "requires the pinned Rust toolchain"]
def host_access_errors_and_pending_writes_match_rust : IO Unit := do
  compareWithRust accessFailures #[.empty,"unchanged".toUTF8]

@[test] def short_byte_loans_share_the_checkers_slot_budget : IO Unit := do
  let s ← Scratch.empty "borrow limit"
  let compiler ← s.cli
  -- Two slots for the stream parameter and the vector, one for each
  -- short-lived child. Each child ends before the next one begins.
  let start := "let mut v: Vec<U8> = [0];\n"
  let step := "{let b = &mut v; let _ = b;};\n"
  for n in #[16, 256, 1024, 4094, 4095] do
    let file ← s.write "many.vast" (program (start ++ String.join (List.replicate n step)))
    let args := #["check",file.toString,"--dep",s!"monad={(← root) / "monad"}"]
    let out ← (compiler.args args).output (some 30)
    if n <= 4094 then success out
    else
      discard <| expectCode out "E_LIMIT"
      expect! out.err.contains "local slot limit", out.err

end Vastitas.Test.FileIO
