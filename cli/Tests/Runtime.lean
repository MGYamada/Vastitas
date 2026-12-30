import cli.Runtime.Header
import cli.Runtime.Safety
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Exercise the object generator's checker, not a reimplementation for
bad examples. Exercise the byte semantics separately. -/
namespace Vastitas.Runtime.Tests
open IR

-- These modules belong to the driver, outside the kernel and oracle
-- audit. Check private theorems as well as the exported memory results.
open Lean Elab Command in
run_cmd do
  let header := (← getEnv).header
  let mut checked : NameSet := {}
  for mod in header.moduleNames, data in header.moduleData do
    unless (`cli.Runtime).isPrefixOf mod do continue
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "runtime axiom {info.name}"
      let .thmInfo thm := info | continue
      for ax in ← collectAxioms thm.name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "runtime theorem {thm.name} depends on {ax}"
      checked := checked.insert (privateToUserName thm.name)
  for name in [`Vastitas.Runtime.IR.checkFunction_safe, `Vastitas.Runtime.Memory.run_safe,
      `Vastitas.Runtime.Memory.run_error, `Vastitas.Runtime.Memory.copy_bytes,
      `Vastitas.Runtime.Exact.tagMask_iff, `Vastitas.Runtime.Exact.sum_bound] do
    unless checked.contains name do throwError "missing runtime theorem {name}"

#guard Header.generate.toOption == some (include_str "../../lean-kernel/native/runtime_abi.h")

private def probe (right : Right := .read) (size : Nat := 8) (result : Ty := .i64)
    (promise : Promises := {}) : Function :=
  fn "probe" [.ptr right size] result do ret (.load .i64 (p 0) promise)

private def rejected (f : Function) (message : String) : Bool :=
  match emit .linux libc [f] with
  | .error s => s.contains message
  | .ok _ => false

#guard (emit .linux libc [probe]).toOption.isSome
#guard rejected (probe .write) "permission"
#guard rejected (probe .read 7) "bounds"
#guard rejected (probe .read 8 .i32) "expected"
#guard rejected (probe (promise := { alignment := 8 })) "promise"
#guard rejected (probe (promise := { inbounds := true })) "promise"
#guard rejected { probe with promises := { noalias := true } } "unsupported LLVM promise"
#guard rejected { probe with promises := { nuw := true } } "unsupported LLVM promise"
#guard rejected (fn "bad" [rw] .void do invoke "changed_free" [p 0]; done) "unknown runtime callee"
#guard rejected (fn "bad" [ro] .void do invoke "free" [p 0]; done) "expected"
#guard rejected (fn "bad" [rw] .void do invoke "free" [p 0]; done) "allocation base"
#guard rejected (fn "bad" [allocationPtr] .void do invoke "free" [(p 0).atByte 1]; done) "allocation base"
#guard rejected (fn "bad" [] .void do invoke "free" [.stack 8]; done) "allocation base"
#guard rejected (fn "bad" [] .void do invoke "free" [.stack 88 .arena]; done) "invalid stack"
#guard rejected (fn "bad" [.ptr .modify 1 .arena] .void done) "invalid ABI types"
#guard rejected (fn "bad" [.ptr .read 40 .layout] .void done) "invalid ABI types"
#guard rejected (fn "bad" [] .void do discard <| save (.null .layout); done) "invalid null"
#guard rejected (fn "bad" [ro] .void do put (p 0) 42; done) "permission"
#guard rejected (fn "bad" [.ptr .write 7,ro] .void do memcpy (p 0) (p 1) 8; done) "bounds"
#guard rejected (fn "bad" [.ptr .read 8] .i64 do ret ((p 0).get 1)) "bounds"
#guard rejected (fn "bad" [] .i64 do ret ((E.stream .used).get 1)) "bounds"
#guard rejected (fn "bad" [.ptr .read 8] .void do
  discard <| save (.load .f32x4 (p 0))
  done) "bounds"
#guard rejected (fn "bad" [.ptr .write 8,.f64] .void do
  put (p 0) (.splat (p 1))
  done) "bounds"
#guard rejected (fn "bad" [.i64] .void do
  discard <| save (.splat (p 0))
  done) "floating-point"
#guard rejected (fn "bad" [.f32x4] .void done) "invalid ABI types"
#guard rejected (fn "bad" [.i64x2] .void done) "invalid ABI types"
#guard rejected (fn "bad" [ro] .void do
  discard <| save (.join64 (p 0) 0)
  done) "expected"
#guard rejected (fn "bad" [.ptr .read 15] .void do
  discard <| save (.load .i64x2 (p 0))
  done) "bounds"

-- The diagnostic ABI reads two full words. A short stack buffer must
-- fail at the call, before it can turn into a dynamically sized argument.
private def shortPayload : Function := fn "short" [] .i64 do
  ret (.call "vstorage_expect_message" [.stack 512,512,0,0,n8 1,.stack 8,.stack 16])

#guard match emit .linux (libc ++ Storage.imports .linux) (shortPayload :: Storage.functions) with
  | .error e => e.contains "expected" && e.startsWith "short:"
  | .ok _ => false
#guard rejected (fn "bad" [.ptr .read 8] ro do ret (.load ro (p 0))) "invalid load"
-- An output buffer and its separate capacity must still match after
-- the signature has accepted the pointer as a dynamically sized loan.
private def messageCall (size : Nat) (capacity : E) : Function := fn "message_call" [.i64] .i64 do
  ret (.call "vstorage_expect_message" [.stack size,capacity,0,0,n8 1,.stack 16,.stack 16])

private def checkMessageCall (size : Nat) (capacity : E) : Except String String :=
  emit .linux (libc ++ Storage.imports .linux) (messageCall size capacity :: Storage.functions)

#guard (checkMessageCall 512 512).toOption.isSome
#guard match checkMessageCall 511 512 with
  | .error e => e.contains "bounds" && e.startsWith "message_call:"
  | .ok _ => false
#guard match checkMessageCall 512 (p 0) with
  | .error e => e.contains "unbounded transfer" && e.startsWith "message_call:"
  | .ok _ => false

#guard rejected (fn "bad" [ro] ro do ret ((p 0).getPtr ro)) "no pointer field"
#guard rejected (fn "bad" [Storage.inputDense] rw do ret (p 0).getPtr) "invalid indirect"
#guard rejected (fn "bad" [.i64] .i64 do ret ((p 0).get 0)) "expected a byte region"
#guard rejected (fn "bad" [.ptr .read 8] .i64 do
  whenE (.const .bit 0) (put (p 0) 0)
  ret 0) "permission"
#guard rejected (fn "bad" [] .i64 do
  whenE (.const .bit 1) do discard <| save (n 3 + 4)
  ret (.localVal 1)) "out-of-scope"

private def rejectedVa (variadic : Bool) (cell : E) (message : String) : Bool :=
  let f := fn "test_va" [.i32] .void do invoke "llvm.va_start.p0" [cell]; done
  match emit .linux Primitive.imports [{ f with sig := { f.sig with variadic } }] with
  | .error e => e.contains message
  | .ok _ => false

#guard rejectedVa false (.stack 24 .vaList) "variadic operation"
#guard rejectedVa true (.stack 8 .vaList) "invalid stack"
#guard rejectedVa true ((E.stack 25).atByte 1) "expected"
#guard rejectedVa true (.null (.record .modify .vaList)) "invalid null"

private def supported (host : Host) : Bool :=
  let parts : Parts := ⟨true,true,true,true,true,true,false⟩
  match emit host (parts.imports host) parts.definitions with
  | .error _ => false
  | .ok text =>
    text.contains "define i32 @vstorage_fill" &&
    text.contains "define ptr @vastitas_nat_add_v1" &&
    text.contains "define i32 @vdiagonal_adjoint" &&
    text.contains "define i32 @vq_storage_gemm" &&
    text.contains "define i32 @vq_storage_diagonal_pair" &&
    text.contains "define void @vfloat64_cdiv" &&
    ["s","d","c","z"].all (fun code => text.contains s!"call void @cblas_{code}gemm(") &&
    !text.contains " contract " && !text.contains " fast " &&
    !([" noalias ", " inbounds ", " nuw "].any (text.contains ·))

#guard rejected (fn "bad" [] .i32 do ret .backendOnce) "initializer"
#guard rejected (fn "bad" [ro] .i64 do ret ((E.payload .text (p 0)).get 0)) "expected"
#guard rejected (fn "bad" [Ty.object] Ty.object do ret (.runStep (p 0) (p 0))) "expected"
#guard rejected (fn "bad" [Ty.object] Ty.object do ret (.runStep (.null .step) (p 0))) "invalid null"
#guard rejected (fn "bad" [] .i64 do ret ((E.stream .once).get 0)) "opaque"
#guard rejected (fn "bad" [] .i64 do ret ((E.stream .token).get 0)) "region"
#guard rejected (fn "bad" [] .void do discard <| save (.stack 39 .coefficient); done) "stack"
#guard ([Host.darwin,.linux].all fun host =>
  let parts : Parts := {exact := true, stdio := true}
  (emit host (parts.imports host) parts.definitions).toOption.any fun ir =>
    ir.contains "define ptr @vastitas_io_read_vec_v1" && !ir.contains "cblas")
#guard supported .darwin
#guard supported .linux
#guard (hostOf "i386-linux-gnu").toOption.isNone

open Memory

private def loan (right : Right) (start : Nat := 0) (extent : Nat := 8) : Loan :=
  ⟨0, start, extent, right⟩

private def fails (r : Memory.Result α) (expected : Status) : Bool :=
  match r with
  | .error status => decide (status = expected)
  | .ok _ => false

private def traceExamples : Memory.Result Bool := do
  let empty : Table := { budget := 32 }
  let args := [loan .read, loan .write, loan .modify 4, loan .modify 8]
  let alloc : Event := .alloc 0 .c64 1 true
  let hole ← run args empty [alloc, .write 1 0 [0,1,2], .write 1 4 [4,5,6,7]]
  let src : Access := ⟨0,0,8⟩
  let dst : Access := ⟨3,0,8⟩
  let collision : Access := ⟨2,0,8⟩
  let ready ← run args hole [.write 1 3 [3], .read src, .transfer src dst]
  let bytes ← load ready args dst
  let after ← release ready 0
  let zero ← allocate empty 4095 .c32 0 false
  let endByte ← load ready [loan .read 16 0] ⟨0,0,0⟩
  return bytes == [0,1,2,3,4,5,6,7] && endByte.isEmpty && zero.used == 0 &&
    fails (load hole args src) .uninitialized && fails (copy hole args src dst) .uninitialized &&
    fails (store ready args 0 0 [1]) .permission && fails (load ready args ⟨1,0,1⟩) .permission &&
    fails (copy ready args src collision) .alias && fails (load ready args ⟨0,1,8⟩) .bounds &&
    fails (load ready [loan .read 9] src) .bounds && fails (load after args src) .handle &&
    fails (allocate after 0 .f32 0 true) .handle && fails (release after 0) .handle &&
    fails (allocate empty 4096 .f32 0 true) .handle &&
    fails (allocate empty 1 .f64 1 false) .allocation &&
    fails (allocate empty 1 .f32 9 true) .allocation &&
    fails (allocate empty 1 .c32 (2^60) true) .bounds &&
    fails (resolve ready args src .read { alignment := 4 }) .promise &&
    (commit ready (release ready 42)).used == 16

#guard traceExamples.toOption == some true

end Vastitas.Runtime.Tests
