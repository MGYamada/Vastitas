import Lean
import cli.LLVM.API

/-! Generate the two halves of the connection to `llvm-sys` from the
declarations in `cli/LLVM/API.lean`: `lib.rs`, which names each function under
its declared type, and `llvm.c`, which converts between Lean and C values. The
representation of each argument is the one that the Lean compiler recorded. An
unknown type is a build error.

Lake runs this file. `VASTITAS_LLVM_CONNECTION` is the output directory, and
`VASTITAS_LLVM_ARCHIVES` the record of the linked LLVM archives. Without a
record the C half calls no Rust, and each function ends the process.
`LLVM.available` is then false, and the compiler calls none of them. -/
open Lean Compiler.LCNF

namespace Vastitas.Host.LLVM

/-- How a type crosses from Lean through C to Rust. -/
private structure Kind where
  /-- The type in Lean's compiled code. -/
  lean : Name
  c : String
  rust : String
  /-- The C value of a Lean argument. -/
  value : String → String
  /-- The boxed Lean object and the unboxed Lean value of a C result. -/
  boxed : String → String
  result : String → String

private def pointer (c rust : String) : Kind where
  lean := `USize
  c; rust
  value x := s!"({c}){x}"
  boxed x := s!"lean_box_usize((size_t){x})"
  result x := s!"(size_t){x}"

private def kind (type : Name) : CoreM Kind := do
  match type with
  | ``USize => return {
      lean := `USize, c := "size_t", rust := "usize"
      value := id, boxed := (s!"lean_box_usize({·})"), result := id }
  | ``UInt32 => return {
      lean := `UInt32, c := "unsigned", rust := "c_uint"
      value := id, boxed := (s!"lean_box_uint32({·})"), result := id }
  | ``Bool => return {
      lean := `UInt8, c := "int", rust := "LLVMBool"
      value := id, boxed := (s!"lean_box({·} != 0)"), result := (s!"{·} != 0") }
  | ``Borrowed => return pointer "const char *" "*const c_char"
  | ``Message => return pointer "char *" "*mut c_char"
  | ``Text => return {
      pointer "const char *" "*const c_char" with
      lean := `obj, value := (s!"(const char *)lean_sarray_cptr({·})") }
  | _ =>
    let .str `Vastitas.Host.LLVM name := type | throwError "unsupported LLVM type {type}"
    let some (.inductInfo info) := (← getEnv).find? type | throwError "unsupported LLVM type {type}"
    unless name.startsWith "LLVM" do throwError "unsupported LLVM type {type}"
    if name.endsWith "Ref" && isStructure (← getEnv) type then return pointer "void *" name
    unless (← isEnumType type) && info.ctors.length > 1 do throwError "unsupported LLVM type {type}"
    return { lean := `UInt8, c := "int", rust := name, value := (s!"(int){·}"), boxed := id, result := id }

private def constant (type : Expr) : CoreM Kind := do
  let .const name _ := type | throwError "unsupported LLVM type {type}"
  kind name

/-- The components of a tuple type, none for `Unit`. -/
private partial def components (type : Expr) : List Expr :=
  if type.isConstOf ``Unit then []
  else if type.isAppOfArity ``Prod 2 then type.appFn!.appArg! :: components type.appArg!
  else [type]

private def leanType : Name → CoreM String
  | `USize => return "size_t"
  | `UInt8 => return "uint8_t"
  | `obj => return "lean_object *"
  | other => throwError "unsupported representation {other}"

private def commas (items : List String) : String := String.intercalate ", " items

/-- Emit the line breaks of the pinned rustfmt without requiring a
formatter in a source installation. Every item is one typed constant. -/
private def rustConstant (target name arrow : String) (types : List String) : String := Id.run do
  let lhs := s!"static {target}:"
  let sig := s!"unsafe extern \"C\" fn({commas types}){arrow}"
  let decl := s!"{lhs} {sig} ="
  let line := s!"{decl} {name};"
  if line.length ≤ 100 then return line
  if decl.length ≤ 100 then return s!"{decl}\n    {name};"
  if lhs.length > 50 && sig.length + 6 ≤ 100 then
    return s!"{lhs}\n    {sig} =\n    {name};"
  let args := String.join <| types.map (fun x => s!"    {x},\n")
  return s!"{lhs} unsafe extern \"C\" fn(\n{args}){arrow} = {name};"

/-- The C function that Lean calls, and the Rust constant that holds the LLVM
function for it. Rust accepts only the exact type of the function there. -/
private def connection (decl : Name) (linked : Bool) : CoreM (String × String) := do
  let some info := (← getEnv).find? decl | throwError "missing declaration {decl}"
  let some compiled ← getImpureSignature? decl | throwError "{decl} has no compiled signature"
  let .str _ name := decl | throwError "unnamed declaration"
  let (parameters, output) ← Meta.MetaM.run' <| Meta.forallTelescope info.type fun xs output =>
    return (← xs.toList.mapM fun x => do return (← Meta.inferType x).consumeMData, output)
  unless output.isAppOfArity ``BaseIO 1 do throwError "{decl} must return in BaseIO"
  let output := output.appArg!
  -- The compiled signature ends with the state of the world.
  unless compiled.params.size == parameters.length + 1 do throwError "{decl}: unexpected signature"
  let mut arguments := #[]
  for type in parameters, parameter in compiled.params, i in [0:parameters.length] do
    let kind ← constant type
    unless parameter.type.isConstOf kind.lean && (kind.lean != `obj || parameter.borrow) do
      throwError "{decl}: argument {i} has the representation {parameter.type}"
    arguments := arguments.push (s!"a{i}", kind)
  let (value, written) := if output.isAppOfArity ``Result 2
    then (output.appFn!.appArg!, components output.appArg!) else (output, [])
  let value ← (components value).mapM constant
  let written ← written.zipIdx.mapM fun (type, i) => return (s!"w{i}", ← constant type)
  let returned := if written.isEmpty then value.head?.elim `obj (·.lean) else `obj
  unless compiled.type.isConstOf returned || (value.isEmpty && compiled.type.isConstOf `tagged) do
    throwError "{decl}: the result has the representation {compiled.type}"
  let space (type : String) := if type.endsWith "*" then type else type ++ " "
  let cResult := value.head?.elim "void" (·.c)
  let target := "vllvm_sys_" ++ name
  let prototype := commas <| (arguments.toList.map (·.2.c)) ++ written.map (fun (_, k) => space k.c ++ "*")
  let mut c := "\n"
  if linked then
    c := c ++ s!"extern {space cResult}(*const {target})({if prototype.isEmpty then "void" else prototype});\n"
  let formals ← arguments.toList.mapM fun (x, k) => return space (← leanType k.lean) ++ x
  c := c ++ s!"{space (← leanType returned)}vllvm_{name}({if formals.isEmpty then "void" else commas formals}) \{\n"
  unless linked do return (c ++ "    abort();\n}\n", "")
  for (x, k) in written do c := c ++ s!"    {space k.c}{x} = 0;\n"
  let call := s!"{target}({commas <| arguments.toList.map (fun (x, k) => k.value x) ++ written.map ("&" ++ ·.1)})"
  c := c ++ (value.head?.elim s!"    {call};\n" fun k => s!"    {space k.c}r = {call};\n")
  if written.isEmpty then
    c := c ++ s!"    return {value.head?.elim "lean_box(0)" (·.result "r")};\n}\n"
  else
    let boxed := written.map fun (x, k) => k.boxed x
    let tuple := boxed.dropLast.foldr (fun x rest => s!"v_pair({x}, {rest})") boxed.getLast!
    c := c ++ s!"    return v_pair({value.head?.elim "lean_box(0)" (·.boxed "r")}, {tuple});\n}\n"
  let types := arguments.toList.map (·.2.rust) ++ written.map (s!"*mut {·.2.rust}")
  let arrow := value.head?.elim "" (" -> " ++ ·.rust)
  let rust := s!"#[unsafe(no_mangle)]\n{rustConstant target name arrow types}\n"
  return (c, rust)

private def cHeader := "// Generated from cli/LLVM/API.lean.
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

static inline lean_object *v_pair(lean_object *first, lean_object *second) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, first);
    lean_ctor_set(pair, 1, second);
    return pair;
}

uint8_t vllvm_has_nul(lean_object *bytes) {
    size_t size = lean_sarray_size(bytes);
    return size && memchr(lean_sarray_cptr(bytes), 0, size) != NULL;
}

uint8_t vllvm_holds(lean_object *text, lean_object *bytes) {
    size_t size = lean_sarray_size(bytes);
    const uint8_t *data = lean_sarray_cptr(text);
    return lean_sarray_size(text) == size + 1 && data[size] == 0 &&
           (size == 0 || memcmp(data, lean_sarray_cptr(bytes), size) == 0);
}

lean_object *vllvm_string(size_t address) {
    size_t size = strlen((const char *)address);
    lean_object *copy = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(copy), (const void *)address, size);
    return copy;
}

lean_object *vllvm_keep(lean_object *text) {
    (void)text;
    return lean_box(0);
}
"

private def rustHeader := "// Generated from cli/LLVM/API.lean.
use llvm_sys::{
    analysis::*, core::*, error::*, ir_reader::*, prelude::*, target::*, target_machine::*,
    transforms::pass_builder::*,
};
use std::ffi::{c_char, c_uint};

"

run_cmd do
  let some out ← IO.getEnv "VASTITAS_LLVM_CONNECTION"
    | throwError "VASTITAS_LLVM_CONNECTION must be the output directory"
  unless (← Elab.Command.liftCoreM <| toMonoType (mkConst ``Text)).isConstOf ``ByteArray do
    throwError "a string must have the representation of its bytes"
  let env ← getEnv
  let some index := env.getModuleIdx? `cli.LLVM.API | throwError "missing module cli.LLVM.API"
  let names := env.header.moduleData[index]!.constNames.filter fun name =>
    name.getPrefix == `Vastitas.Host.LLVM && !name.isInternal
  let record := (← IO.getEnv "VASTITAS_LLVM_ARCHIVES").getD ""
  let linked := !record.isEmpty
  let mut c := cHeader ++ s!"\nuint8_t vllvm_available(void) \{ return {if linked then 1 else 0}; }\n\n" ++
    s!"lean_object *vllvm_archives(void) \{\n    static const char record[] = {record.quote};\n" ++
    "    lean_object *copy = lean_alloc_sarray(1, sizeof(record) - 1, sizeof(record) - 1);\n" ++
    "    memcpy(lean_sarray_cptr(copy), record, sizeof(record) - 1);\n    return copy;\n}\n"
  let mut rust := rustHeader
  let mut functions := ""
  for name in names.qsort Name.lt do
    if let some (.inductInfo info) := env.find? name then
      if !isStructure env name && info.ctors.length > 1 then
        for constructor in info.ctors, value in [0:info.ctors.length] do
          let .str (.str _ type) last := constructor | throwError "unnamed constructor"
          rust := rust ++ s!"const _: () = assert!({type}::{last} as u32 == {value});\n"
    let some symbol := getExternNameFor env `c name | continue
    if symbol == s!"vllvm_{name.getString!}" && name.getString!.startsWith "LLVM" then
      let (half, other) ← Elab.Command.liftCoreM (connection name linked)
      c := c ++ half
      functions := functions ++ other
  IO.FS.writeFile (System.FilePath.mk out / "llvm.c") c
  IO.FS.writeFile (System.FilePath.mk out / "lib.rs") (rust ++ functions)

end Vastitas.Host.LLVM
