target triple = "\78\38\36\5F\36\34\2D\75\6E\6B\6E\6F\77\6E\2D\6C\69\6E\75\78\2D\67\6E\75"
target datalayout = "\65\2D\6D\3A\65\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\66\38\30\3A\31\32\38\2D\6E\38\3A\31\36\3A\33\32\3A\36\34\2D\53\31\32\38"

; table 2 : 0 1
define internal i32 @vq_t0(i32 %x) {
start:
  switch i32 %x, label %miss [ i32 0, label %case0 i32 1, label %case1 ]
case0:
  ret i32 0
case1:
  ret i32 1
miss:
  ret i32 4294967295
}
; table 2 2 : 0 1 1 0
define internal i32 @vq_t1(i32 %x, i32 %y) {
start:
  %rowOK = icmp ult i32 %x, 2
  %colOK = icmp ult i32 %y, 2
  %both = and i1 %rowOK, %colOK
  br i1 %both, label %lookup, label %miss
lookup:
  %base = mul i32 %x, 2
  %index = add i32 %base, %y
  switch i32 %index, label %miss [ i32 0, label %case0 i32 1, label %case1 i32 2, label %case2 i32 3, label %case3 ]
case0:
  ret i32 0
case1:
  ret i32 1
case2:
  ret i32 1
case3:
  ret i32 0
miss:
  ret i32 4294967295
}
; flow -> Finite
define internal i32 @vq_f0() {
; block ()
b0:
  %b0v0 = sub i32 1, 0
  ret i32 %b0v0
}
; flow -> Finite
define internal i32 @vq_f1(i32 %b0v0, i32 %b0v1) {
; block (Finite, Finite)
b0:
  %b0v2 = call i32 @vq_t0(i32 %b0v1)
  %b0v3 = sub i32 1, 0
  %b0v4 = call i32 @vq_t1(i32 %b0v3, i32 %b0v2)
  %b0v5 = call i32 @vq_t1(i32 %b0v4, i32 %b0v0)
  ret i32 %b0v5
}
; flow -> Finite
define internal i32 @vq_f2(i32 %b0v0) {
; block (Finite)
b0:
  %b0v1 = add i32 0, 0
  %b0v2 = call i32 @vq_f0()
  %b0v3 = call i32 @vq_f1(i32 %b0v0, i32 %b0v2)
  ret i32 %b0v3
}
; flow -> Status
define internal i32 @vq_f3() {
; block ()
b0:
  %b0v0 = add i32 0, 0
  %b0v1 = sub i32 1, 0
  %b0v2 = add i32 0, 0
  %b0v3 = call i32 @vq_f2(i32 %b0v1)
  %b0v4 = sub i32 1, 0
  %cmp0_5 = icmp eq i32 %b0v3, %b0v4 ; finite
  %b0v5 = zext i1 %cmp0_5 to i32
  %cond0 = icmp ne i32 %b0v5, 0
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
define i32 @main() {
entry:
  %status = call i32 @vq_f3()
  ret i32 %status
}
