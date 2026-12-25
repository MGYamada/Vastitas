target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

; flow -> Bool
define internal i32 @vq_f0(i32 %b0v0) {
; block (Bool)
b0:
  %b0v1 = or i32 0, 1
  %b0v2 = and i32 %b0v0, %b0v1
  ret i32 %b0v2
}
; flow -> Status
define internal i32 @vq_f1() {
; block ()
b0:
  %b0v0 = or i32 0, 1
  %b0v1 = call i32 @vq_f0(i32 %b0v0)
  %cond0 = icmp ne i32 %b0v1, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  br label %b1
e0_2:
  br label %b2
; block ()
b1:
  %b1v0 = sub i32 42, 0 ; status 42
  br label %e1_3
e1_3:
  br label %b3
; block ()
b2:
  %b2v0 = sub i32 7, 0 ; status 7
  br label %e2_3
e2_3:
  br label %b3
; block (Status)
b3:
  %b3v0 = phi i32 [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]
  ret i32 %b3v0
}
; flow -> Bool
define internal i32 @vq_f2(i32 %b0v0) {
; block (Bool)
b0:
  %b0v1 = or i32 0, 0
  %b0v2 = and i32 %b0v0, %b0v1
  ret i32 %b0v2
}
define i32 @main() {
entry:
  %status = call i32 @vq_f1()
  ret i32 %status
}
