import cli.Runtime.Exact

/-! Adapt ExactFlow's variadic primitive calls to the owned operand list
of VastitasKernel.PrimitiveRuntime. The erased program determines every
argument tag and count. Evaluation remains in the existing Lean modules. -/
namespace Vastitas.Runtime.Primitive
open IR Exact

private def initializer := "initialize_vastitas__kernel_VastitasKernel_PrimitiveRuntime"

def imports : List Sig :=
  [foreignFn "llvm.va_start.p0" [rw] .void, foreignFn "llvm.va_end.p0" [rw] .void,
   foreignFn "lean_internal_panic" [ro] .void, foreignFn "lean_mk_string" [ro] obj,
   foreignFn initializer [.i8] obj,
   foreignFn "vastitas_primitive_operand_int" [obj] obj,
   foreignFn "vastitas_primitive_operand_nat" [obj] obj,
   foreignFn "vastitas_primitive_operand_push" [obj,obj] obj,
   foreignFn "vastitas_primitive_run" [obj,obj] obj,
   foreignFn "vastitas_primitive_result_bool" [obj] .i32] ++
  ["nat","pair","indexed"].map fun k => foreignFn s!"vastitas_primitive_result_{k}" [obj] obj

private def panic (test : E) : M Unit := do
  whenE test do
    invoke "lean_internal_panic" [.string "invalid call of an indexed primitive"]
    unreachableCode

private def start := fn (v "initialize_primitives") [] .void do
  invoke "lean_initialize_runtime_module" []
  let result ← save (.call initializer [n8 1])
  panic ((E.tag result).ne (n8 0))
  drop result
  invoke "lean_io_mark_end_initialization" []
  done

private def operand := helper "vs_operand" [.i32,obj] obj do
  keep (p 1)
  reject ((p 0).eq (n32 0)) (.call "vastitas_primitive_operand_int" [p 1])
  reject ((p 0).eq (n32 1)) (.call "vastitas_primitive_operand_nat" [p 1])
  panic ((p 0).ne (n32 6))
  ret (p 1)

private def entry (kind : String) : Function :=
  let isBool := kind == "bool"
  let sig : Sig := {
    name := v ("primitive_" ++ kind), result := if isBool then .i32 else obj
    params := [ro,.i32], variadic := true }
  let body : M Unit := do
    -- The native va_list fits in 24 bytes on both targets.
    let list ← save (.stack Shape.vaList.size .vaList)
    let reversed ← save .slot
    poke reversed (.box 0)
    invoke "llvm.va_start.p0" [list]
    each (p 1).word fun _ => do
      let tag ← save (.vararg list .i32)
      let raw ← save (.vararg list obj)
      let value ← save (.call "vs_operand" [tag,raw])
      poke reversed (.call "vastitas_primitive_operand_push" [value,.peek reversed])
    invoke "llvm.va_end.p0" [list]
    let result ← save (.call "vastitas_primitive_run" [.call "lean_mk_string" [p 0],.peek reversed])
    let option ← save (.call s!"vastitas_primitive_result_{kind}" [result])
    if isBool then
      panic (option.gt (n32 1))
      ret option
    else
      panic (scalar option)
      let out ← save (.field option false)
      keep out
      drop option
      ret out
  { sig, body }

def functions := [start,operand] ++ ["bool","nat","pair","indexed"].map entry

end Vastitas.Runtime.Primitive
