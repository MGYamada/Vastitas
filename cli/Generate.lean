import Lean
import cli.Host

/-! Build-only generator for the transitional driver ABI. Use the elaborated
Lean declarations and export names. Unknown types, in particular arbitrary
pointers or polymorphic entries, are build errors. The CLI links Init and Std. -/
open Lean Vastitas.Host

private def preamble := r#"// Generated from cli/Host.lean. Slices cross the ABI only during a call.
use std::{ffi::c_void, marker::PhantomData};

#[repr(C)]
struct View<'a, T> {
    ptr: *const T,
    len: usize,
    lifetime: PhantomData<&'a [T]>,
}

impl<'a, T> From<&'a [T]> for View<'a, T> {
    fn from(slice: &'a [T]) -> Self {
        Self { ptr: slice.as_ptr(), len: slice.len(), lifetime: PhantomData }
    }
}

#[repr(C)]
pub(crate) struct Input<'a> {
    canonical: View<'a, u8>,
    path: View<'a, u8>,
    kind: View<'a, u8>,
    dev: u64,
    ino: u64,
}

impl<'a> Input<'a> {
    pub(crate) fn new(canonical: &'a [u8], path: &'a [u8], kind: &'a str, id: (u64, u64)) -> Self {
        Self { canonical: canonical.into(), path: path.into(), kind: kind.as_bytes().into(),
               dev: id.0, ino: id.1 }
    }
}

#[repr(C)]
struct Bytes {
    ptr: *const u8,
    len: usize,
}

unsafe extern "C" { fn v_release(owner: *mut c_void); }

// Own one immutable Lean string. Keep it on the constructing thread.
#[repr(transparent)]
pub(crate) struct Text(*mut c_void);

impl Text {
    pub(crate) fn new(s: &str) -> Self {
        unsafe extern "C" { fn v_text(s: View<'_, u8>) -> *mut c_void; }
        // The bridge copies this validated slice during the call.
        Self(unsafe { v_text(s.as_bytes().into()) })
    }
}

impl Drop for Text {
    fn drop(&mut self) {
        unsafe { v_release(self.0) }
    }
}

#[repr(C)]
pub(crate) struct Reply {
    owner: *mut c_void,
    data: Bytes,
    extra: Bytes,
    pub(crate) first: u64,
    pub(crate) second: u64,
    failed: u8,
}

impl Reply {
    // The owned, immutable Lean value keeps both non-null arrays alive.
    // Raw pointers also prevent this single-threaded owner from being sent.
    pub(crate) fn data(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.data.ptr, self.data.len) }
    }
    pub(crate) fn extra(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.extra.ptr, self.extra.len) }
    }
    fn result(self) -> Result<Self, String> {
        if self.failed == 0 { Ok(self) }
        else { Err(String::from_utf8_lossy(self.data()).into_owned()) }
    }
}

impl Drop for Reply {
    fn drop(&mut self) {
        // Each return of v_finish transfers exactly one reference.
        unsafe { v_release(self.owner) }
    }
}

#[cfg(feature = "llvm-native")]
type Emitter = unsafe extern "C" fn(View<'_, u8>, View<'_, u8>, View<'_, u8>) -> *mut c_void;

#[cfg(feature = "llvm-native")]
unsafe extern "C" fn emit_object(ir: View<'_, u8>, file: View<'_, u8>, dest: View<'_, u8>) -> *mut c_void {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt, path::Path};
    unsafe extern "C" { fn v_object_result(message: View<'_, u8>, failed: u8) -> *mut c_void; }
    // These three views live until the synchronous Lean call returns.
    let bytes = unsafe { std::slice::from_raw_parts(ir.ptr, ir.len) };
    let file = unsafe { std::slice::from_raw_parts(file.ptr, file.len) };
    let dest = unsafe { std::slice::from_raw_parts(dest.ptr, dest.len) };
    let path = |s| Path::new(OsStr::from_bytes(s));
    let result = std::panic::catch_unwind(|| {
        super::llvm_backend::emit_object(bytes, path(file), path(dest))
    }).unwrap_or_else(|panic| {
        // Never unwind through the Lean runtime or drop a panicking payload.
        std::mem::forget(panic);
        Err("LLVM adapter panicked".to_owned())
    });
    // The bridge copies the error before this stack frame returns.
    let error = result.err();
    let text = error.as_deref().unwrap_or_default();
    unsafe { v_object_result(text.as_bytes().into(), u8::from(error.is_some())) }
}
"#

private structure Arg where
  param : String
  ffi : String
  setup : String := ""
  actual : String
  ctype : String
  leanArg : String

private def argument (x : String) (ty : Expr) : Except String Arg := do
  let view := fun param ffi ctype leanArg =>
    {param,ffi,actual := x ++ ".into()",ctype,leanArg : Arg}
  if ty.isConstOf `UInt64 then
    return {param := "u64",ffi := "u64",actual := x,ctype := "uint64_t",leanArg := x}
  if ty.isConstOf `ByteArray || ty.isConstOf `Vastitas.Host.Path then
    return view "&[u8]" "View<'_, u8>" "VView" s!"v_copy({x})"
  if ty.isConstOf `Vastitas.Host.Process.Input then
    return view "&[u8]" "View<'_, u8>" "VView" s!"vhost_request((size_t){x}.ptr, {x}.len)"
  if ty.isConstOf ``ABI.Emitter then
    return {param := "", ffi := "Emitter", actual := "emit_object",
            ctype := "VEmitter", leanArg := s!"vhost_emitter((size_t)&{x})"}
  if ty.isAppOfArity `Array 1 then
    if ty.appArg!.isConstOf `String then
      return view "&[Text]" "View<'_, Text>" "VStrings" s!"v_strings({x})"
    if ty.appArg!.isConstOf `ByteArray then
      return {
        param := "&[&[u8]]", ffi := "View<'_, View<'_, u8>>"
        setup := s!"    let {x}: Vec<_> = {x}.iter().copied().map(View::from).collect();\n"
        actual := x ++ ".as_slice().into()", ctype := "VArray", leanArg := s!"v_array({x})" }
    if ty.appArg!.isConstOf `Vastitas.Host.Files.Protected then
      return view "&[Input<'_>]" "View<'_, Input<'_>>" "VInputs" s!"v_inputs({x})"
  throw s!"unsupported host parameter {ty}"

private def binding (env : Environment) (decl : Name) : Except String (String × String) := do
  let some info := env.find? decl | throw s!"missing declaration {decl}"
  let some exported := getExportNameFor? env decl | throw s!"missing export for {decl}"
  let some tail := exported.toString.dropPrefix? "vcli_" | throw s!"bad symbol {exported}"
  let name := tail.toString
  let mut args := #[]
  let mut ty := info.type
  for i in [:info.type.getForallArity] do
    let x := s!"a{i}"
    args := args.push (x, ← argument x ty.bindingDomain!)
    ty := ty.bindingBody!
  unless ty.isAppOfArity `IO 1 && ty.appArg!.isConstOf ``ABI.Reply do
    throw s!"{decl} must return IO Reply"
  let join := fun (f : String → Arg → String) =>
    String.intercalate ", " <| args.toList.map (fun (x,a) => f x a)
  -- Callers cannot supply their own emitter. Only the linked LLVM feature
  -- has that capability. Both sides agree on the explicit C parameter.
  let types := String.intercalate ", " <| args.toList.filterMap fun (x,a) =>
    if a.param.isEmpty then none else some (x ++ ": " ++ a.param)
  let ffi := join (fun x a => x ++ ": " ++ a.ffi)
  let actuals := join (fun _ a => a.actual)
  let setup := String.join (args.toList.map fun (_,a) => a.setup)
  let cargs := if args.isEmpty then "void" else join (fun x a => a.ctype ++ " " ++ x)
  let leanArgs := join (fun _ a => a.leanArg)
  let c := s!"VReply v_{name}({cargs}) " ++ "{\n    v_enter();\n    return v_finish(" ++
    s!"{exported}({leanArgs}));\n" ++ "}\n"
  let cfg := if ["install", "emit", "link_input"].contains name then "#[cfg(feature = \"llvm-native\")]\n"
    else if name == "tool" then "#[cfg(any(test, feature = \"llvm-native\"))]\n" else ""
  let allow := if args.size > 7 then "#[allow(clippy::too_many_arguments)]\n" else ""
  let rust := cfg ++ allow ++ s!"pub(crate) fn {name}({types}) -> Result<Reply, String> " ++
    "{\n    unsafe extern \"C\" { " ++ s!"fn v_{name}({ffi}) -> Reply;" ++ " }\n" ++ setup ++
    "    // All arguments borrow live slices until the synchronous call returns.\n    unsafe { " ++
    s!"v_{name}({actuals})" ++ " }.result()\n}\n"
  return (c,rust)

run_cmd do
  let some out ← IO.getEnv "VASTITAS_BINDINGS_OUT"
    | throwError "VASTITAS_BINDINGS_OUT must be the Cargo output directory"
  let env ← getEnv
  let mut c := ""
  let mut rust := preamble
  for decl in [``ABI.emit, ``ABI.createTemp, ``ABI.source, ``ABI.flat, ``ABI.probe, ``ABI.inspect, ``ABI.protect,
      ``ABI.revision, ``ABI.linkInput, ``ABI.install, ``ABI.lock, ``ABI.poll, ``ABI.signal, ``ABI.received, ``ABI.tool,
      ``ABI.root, ``ABI.locate, ``ABI.invoke, ``ABI.validate] do
    match binding env decl with
    | .error msg => throwError "{decl}: {msg}"
    | .ok (cc,rs) => c := c ++ cc; rust := rust ++ rs
  IO.FS.writeFile (System.FilePath.mk out / "host_abi.h") c
  IO.FS.writeFile (System.FilePath.mk out / "host_abi.rs") rust
