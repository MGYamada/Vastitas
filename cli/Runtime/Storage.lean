import cli.Runtime.Packing
import cli.Runtime.Diagonal
import cli.Runtime.Message

/-! Entry points of the checked resource module. The program presents a
flat word ABI. Reject each bad word before narrowing it or looking up a
data pointer. The GEMM adapter still uses the system aggregate ABI. -/
namespace Vastitas.Runtime.Storage
open IR

def imports (host : Host) : List Sig :=
  fillImports host ++ messageImports ++
    [{ name := "dprintf", params := [.i32,ro], result := .i32, variadic := true }]

private def report (fmt : String) (args : List E := []) : M Unit := do
  discard <| save (.call "dprintf" ([n32 2,.string fmt] ++ args))

private def checked := helper "vq_checked" [.i32] .i32 do
  reject ((p 0).eq ok) ok
  report "uncaught exception: %s\n" [.call "vstorage_error" [p 0]]
  ret (n32 1)

private def check (status : E) := ret (.call "vq_checked" [status])
private def refuseIf (test status : E) := whenE test (check status)

private def newArena := fn "vq_storage_new" [.i64] arenaPtr do
  let arena ← save (.call "vstorage_new" [p 0])
  whenE arena.isNull do
    discard <| save (.call "vq_checked" [allocation])
  ret arena

private def refuse := fn "vq_storage_refuse" [.i32] .void do
  branch ((p 0).eq ok)
    (report "E_RUNTIME_EXTENT: extent is negative or exceeds the signed native size range\n")
    (report "E_RUNTIME_GUARD: extent, layout or shape preflight failed\n")
  done

private def words (count : Nat) := arenaPtr :: List.replicate count Ty.i64

private def allocate := fn "vq_storage_allocate" (words 3) .i32 do
  refuseIf ((p 1).gt maxId) handle
  refuseIf ((p 2).gt 3) scalarError
  check (.call "vstorage_allocate" [p 0,(p 1).low,(p 2).byte,p 3])

private def drop := fn "vq_storage_drop" (words 1) .i32 do
  refuseIf ((p 1).gt maxId) handle
  check (.call "vstorage_drop" [p 0,(p 1).low])

/-- Four full words, then the low byte of the validated transpose bit.
Initialize the padding as well for aggregate copies. -/
private def view (first : Nat) : M E := do
  let result ← save (.stack 40 .layout)
  for i in [:5] do set64 result (8*i) (p (first+i))
  return result

private def cell (name : String) : Function :=
  let fill := name == "fill"
  let expect := name == "expect"
  let s := if fill then 7 else 9
  fn s!"vq_storage_{name}" (words (s+2) ++ (if expect then [ro] else [])) .i32 do
    refuseIf ((p 1).gt maxId) handle
    refuseIf ((p 6).gt 1) layoutError
    refuseIf ((p s).gt 3) scalarError
    let descriptor ← view 2
    let args := [p 0,(p 1).low,descriptor] ++ (if fill then [] else [p 7,p 8]) ++
      [(p s).byte,p (s+1),p (s+2)]
    if !expect then
      check (.call s!"vstorage_{name}" args)
    else
      let observed ← save (.stack 16)
      let status ← save (.call "vstorage_expect_observed" (args ++ [observed]))
      whenE (status.eq mismatch) do
        let expected ← save (.stack 16)
        put expected (p 10)
        set64 expected 8 (p 11)
        let buf ← save (.stack 512)
        let length ← save (.call "vstorage_expect_message" [buf,512,p 7,p 8,(p 9).byte,observed,expected])
        whenE (length.ne 0) do
          branch (p 12).isNull
            (report "uncaught exception: %s\n" [buf])
            (report "uncaught exception: %s; at %s\n" [buf,p 12])
          ret (n32 1)
      check status

private def exchange := fn "vq_storage_exchange" (words 10 ++ [.ptr .modify 16]) .i32 do
  refuseIf ((p 1).gt maxId) handle
  refuseIf ((p 6).gt 1) layoutError
  refuseIf ((p 9).gt 3) scalarError
  refuseIf ((p 10).gt 2 ||| ((p 10).eq 0 &&& ((p 7).ne 0 ||| (p 8).ne 0))) operation
  let descriptor ← view 2
  check (.call "vs_exchange" [p 0,(p 1).low,descriptor,p 7,p 8,(p 9).byte,(p 10).byte,p 11])

private def transfer (name : String) (extra : Nat) :=
  fn s!"vq_storage_{name}" (words (12+extra)) .i32 do
    refuseIf ((p 1).gt maxId ||| (p 7).gt maxId) handle
    if extra == 0 then refuseIf ((p 6).gt 1 ||| (p 12).gt 1) layoutError
    else refuseIf ((p 6).ne 0 ||| (p 12).ne 0) operation
    let a ← view 2
    let b ← view 8
    let args := [p 0,(p 1).low,a,(p 7).low,b] ++ (List.range extra).map (fun i => p (13+i))
    check (.call s!"vstorage_{name}" args)

private def descriptor (i : Nat) : M E := do
  let bytes := p (i+1)
  let flag := p (i+2)
  refuseIf (bytes.gt 32768 ||| (bytes % 8).ne 0 ||| (bytes.ne 0 &&& (p i).isNull) ||| flag.gt 1) operation
  let out ← save (.stack 24 .diagonal)
  put out (p i)
  set64 out 8 bytes
  set64 out 16 flag
  return out

private def diagonal (adjoint : Bool) :=
  let name := if adjoint then "adjoint" else "scale"
  let weights : List Ty := [ro,.i64,.i64]
  fn s!"vq_storage_diagonal_{name}" (words 14 ++ weights ++ if adjoint then weights else []) .i32 do
    refuseIf ((p 2).gt maxId ||| (p 8).gt maxId) handle
    refuseIf ((p 7).gt 1 ||| (p 13).ne 0 ||| (p 14).gt 1) operation
    refuseIf ((p 1).gt 3) scalarError
    let a ← view 3
    let b ← view 9
    let input ← save (.stack 64 .dense)
    let status ← save (.call "vstorage_prepare_dense" [p 0,(p 2).low,a,input])
    refuseIf (status.ne ok) status
    refuseIf ((input.get8 60).ne (p 1)) scalarError
    let source ← descriptor 15
    let more ← if adjoint then do pure [← descriptor 18] else pure []
    check (.call s!"vdiagonal_{name}" ([p 0,(p 2).low,a,(p 8).low,b,source] ++ more ++ [(p 14).byte]))

def functions : List Function :=
  arenaFunctions ++ cellFunctions ++ packFunctions ++ diagonalFunctions ++ messageFunctions ++
  [checked,newArena,refuse,allocate,drop,cell "fill",cell "store",cell "expect",exchange,
   transfer "copy" 0,transfer "pack3" 3,transfer "regroup3" 5,diagonal false,diagonal true]

end Vastitas.Runtime.Storage
