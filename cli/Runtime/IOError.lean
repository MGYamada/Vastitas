import cli.Runtime.Text

/-! File and standard stream errors. Keep a host code distinct from a
library-defined kind. The latter never manufactures a value of errno.
The public tags follow Effects.IR. Unknown kinds reach the wildcard. -/
namespace Vastitas.Runtime.Streams
open IR Exact

namespace Kind
def invalidInput : Nat := 19
def invalidData : Nat := 20
def writeZero : Nat := 22
def unexpectedEof : Nat := 36
def outOfMemory : Nat := 37
end Kind

def osError (code : E) := wrap 6 (.box code.low.word)
def ioError (kind : Nat) := wrap 7 (.box (n kind))
def errnoCode (host : Host) := (E.call (Output.errno host) []).get32 0

/-- (Darwin, Linux, kind) on the two supported targets. These numbers
classify the OS result, they never replace it in raw_os_error(). Darwin
has two numbers for an unsupported operation, ENOTSUP (45) and EOPNOTSUPP
(102). Linux has one, 95, so its second row never matches. -/
private def osKinds : List (Nat × Nat × Nat) := [
  (2,2,0), (1,1,1), (13,13,1), (61,111,2), (54,104,3), (65,113,4),
  (51,101,5), (53,103,6), (57,107,7), (48,98,8), (49,99,9), (50,100,10),
  (32,32,11), (17,17,12), (35,11,13), (20,20,14), (21,21,15), (66,39,16),
  (30,30,17), (70,116,18), (22,22,Kind.invalidInput), (60,110,21),
  (28,28,23), (29,29,24), (69,122,25), (27,27,26), (16,16,27), (26,26,28),
  (11,35,29), (18,18,30), (31,31,31), (63,36,32), (7,7,33), (4,4,34),
  (78,38,35), (102,95,35), (45,95,35), (12,12,Kind.outOfMemory),
  -- Classifications without stable names still compare distinctly.
  (62,40,40), (36,115,41), (23,23,42), (24,24,42), (5,5,43)]

private def classify := helper "vs_os_kind" [.i64] obj do
  let host ← targetHost
  for (darwin, linux, kind) in osKinds do
    let code := if host == .darwin then darwin else linux
    reject ((p 0).eq (n code)) (.box (n kind))
  ret (.box 39)

def errorFunctions := [
  classify,
  fn (entry "error_kind") [obj] obj do
    let tag ← save (.call (entry "tag") [p 0])
    reject (tag.eq (n32 0)) (.box (n Kind.unexpectedEof))
    reject (tag.lt (n32 4)) (.box (n Kind.invalidData))
    let detail ← save (.field (p 0) false)
    reject (tag.eq (n32 7)) detail
    ret (.call "vs_os_kind" [unbox detail]),
  fn (entry "raw_error") [obj] obj do
    let tag ← save (.call (entry "tag") [p 0])
    reject (tag.lt (n32 4) ||| tag.gt (n32 6)) unit
    let raw ← save (.field (p 0) false)
    -- Legacy stream faults carry an arbitrary Nat. Only real host
    -- numbers representable as I32 may pass through this projection.
    reject (tag.ne (n32 6) &&& ((scalar raw).negated ||| (unbox raw).gt 2147483647)) unit
    keep raw
    ret (wrap 1 raw)]

end Vastitas.Runtime.Streams
