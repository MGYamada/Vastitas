target triple = "\78\38\36\5F\36\34\2D\75\6E\6B\6E\6F\77\6E\2D\6C\69\6E\75\78\2D\67\6E\75"
target datalayout = "\65\2D\6D\3A\65\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\66\38\30\3A\31\32\38\2D\6E\38\3A\31\36\3A\33\32\3A\36\34\2D\53\31\32\38"

; table 2 3 2 : 0 1 2 3 4 5 6 7 8 9 10 11
define internal i32 @vq_t0(i32 %x, i32 %y, i32 %axis2) {
start:
  %rowOK = icmp ult i32 %x, 2
  %colOK = icmp ult i32 %y, 3
  %both = and i1 %rowOK, %colOK
  %ok2 = icmp ult i32 %axis2, 2
  %inside2 = and i1 %both, %ok2
  br i1 %inside2, label %lookup, label %miss
lookup:
  %base = mul i32 %x, 3
  %index = add i32 %base, %y
  %base2 = mul i32 %index, 2
  %index2 = add i32 %base2, %axis2
  switch i32 %index2, label %miss [ i32 0, label %case0 i32 1, label %case1 i32 2, label %case2 i32 3, label %case3 i32 4, label %case4 i32 5, label %case5 i32 6, label %case6 i32 7, label %case7 i32 8, label %case8 i32 9, label %case9 i32 10, label %case10 i32 11, label %case11 ]
case0:
  ret i32 0
case1:
  ret i32 1
case2:
  ret i32 2
case3:
  ret i32 3
case4:
  ret i32 4
case5:
  ret i32 5
case6:
  ret i32 6
case7:
  ret i32 7
case8:
  ret i32 8
case9:
  ret i32 9
case10:
  ret i32 10
case11:
  ret i32 11
miss:
  ret i32 4294967295
}
; table  : 9
define internal i32 @vq_t1() {
start:
  switch i32 0, label %miss [ i32 0, label %case0 ]
case0:
  ret i32 9
miss:
  ret i32 4294967295
}
; flow -> Finite
define internal i32 @vq_f0(i32 %b0v0, i32 %b0v1, i32 %b0v2) {
; block (Finite, Finite, Finite)
b0:
  %b0v3 = call i32 @vq_t0(i32 %b0v0, i32 %b0v1, i32 %b0v2)
  ret i32 %b0v3
}
; flow -> Bool
define internal i32 @vq_f1(i32 %b0v0, i32 %b0v1) {
; block (Bool, Bool)
b0:
  %b0v2 = xor i32 %b0v0, 1
  %b0v3 = or i32 %b0v2, %b0v1
  ret i32 %b0v3
}
; flow -> Status
define internal i32 @vq_f2() {
; block ()
b0:
  %b0v0 = sub i32 1, 0
  %b0v1 = sub i32 1, 0
  %b0v2 = sub i32 1, 0
  %b0v3 = call i32 @vq_f0(i32 %b0v0, i32 %b0v1, i32 %b0v2)
  %b0v4 = call i32 @vq_t1()
  %cmp0_5 = icmp eq i32 %b0v3, %b0v4 ; finite
  %b0v5 = zext i1 %cmp0_5 to i32
  %b0v6 = or i32 0, 1
  %b0v7 = call i32 @vq_f1(i32 %b0v6, i32 %b0v5)
  %b0v8 = or i32 0, 1
  %b0v9 = or i32 0, 0
  %b0v10 = call i32 @vq_f1(i32 %b0v8, i32 %b0v9)
  %b0v11 = xor i32 %b0v10, 1
  %b0v12 = and i32 %b0v7, %b0v11
  %cond0 = icmp ne i32 %b0v12, 0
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
define internal i32 @vq_f3(i32 %b0v0, i32 %b0v1) {
; block (Bool, Bool)
b0:
  %b0v2 = xor i32 %b0v0, 1
  %b0v3 = xor i32 %b0v1, 1
  %b0v4 = and i32 %b0v2, %b0v3
  ret i32 %b0v4
}
define i32 @main() {
entry:
  %status = call i32 @vq_f2()
  ret i32 %status
}
