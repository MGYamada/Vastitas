target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

; table  : 0
define internal i32 @vq_t0() {
start:
  switch i32 0, label %miss [ i32 0, label %case0 ]
case0:
  ret i32 0
miss:
  ret i32 4294967295
}
; table  : 0
define internal i32 @vq_t1() {
start:
  switch i32 0, label %miss [ i32 0, label %case0 ]
case0:
  ret i32 0
miss:
  ret i32 4294967295
}
; table 1 1 : 0
define internal i32 @vq_t2(i32 %x, i32 %y) {
start:
  %rowOK = icmp ult i32 %x, 1
  %colOK = icmp ult i32 %y, 1
  %both = and i1 %rowOK, %colOK
  br i1 %both, label %lookup, label %miss
lookup:
  %base = mul i32 %x, 1
  %index = add i32 %base, %y
  switch i32 %index, label %miss [ i32 0, label %case0 ]
case0:
  ret i32 0
miss:
  ret i32 4294967295
}
; table 1 1 : 0
define internal i32 @vq_t3(i32 %x, i32 %y) {
start:
  %rowOK = icmp ult i32 %x, 1
  %colOK = icmp ult i32 %y, 1
  %both = and i1 %rowOK, %colOK
  br i1 %both, label %lookup, label %miss
lookup:
  %base = mul i32 %x, 1
  %index = add i32 %base, %y
  switch i32 %index, label %miss [ i32 0, label %case0 ]
case0:
  ret i32 0
miss:
  ret i32 4294967295
}
; flow -> Finite
define internal i32 @vq_f0() {
; block ()
b0:
  %b0v0 = call i32 @vq_t0()
  ret i32 %b0v0
}
; flow -> Finite
define internal i32 @vq_f1() {
; block ()
b0:
  %b0v0 = call i32 @vq_t1()
  ret i32 %b0v0
}
; flow -> Finite
define internal i32 @vq_f2(i32 %b0v0, i32 %b0v1) {
; block (Finite, Finite)
b0:
  %b0v2 = call i32 @vq_t2(i32 %b0v0, i32 %b0v1)
  ret i32 %b0v2
}
; flow -> Finite
define internal i32 @vq_f3(i32 %b0v0, i32 %b0v1) {
; block (Finite, Finite)
b0:
  %b0v2 = call i32 @vq_t3(i32 %b0v0, i32 %b0v1)
  ret i32 %b0v2
}
; flow -> Status
define internal i32 @vq_f4() {
; block ()
b0:
  %b0v0 = call i32 @vq_f0()
  %b0v1 = call i32 @vq_f1()
  %b0v2 = call i32 @vq_f2(i32 %b0v1, i32 %b0v0)
  %b0v3 = sub i32 0, 0
  %cmp0_4 = icmp eq i32 %b0v2, %b0v3 ; finite
  %b0v4 = zext i1 %cmp0_4 to i32
  %cond0 = icmp ne i32 %b0v4, 0
  br i1 %cond0, label %e0_1, label %e0_5
e0_1:
  br label %b1
e0_5:
  br label %b5
; block (Finite, Finite)
b1:
  %b1v0 = phi i32 [ %b0v0, %e0_1 ]
  %b1v1 = phi i32 [ %b0v1, %e0_1 ]
  %b1v2 = call i32 @vq_f3(i32 %b1v0, i32 %b1v1)
  %b1v3 = sub i32 0, 0
  %cmp1_4 = icmp eq i32 %b1v2, %b1v3 ; finite
  %b1v4 = zext i1 %cmp1_4 to i32
  %cond1 = icmp ne i32 %b1v4, 0
  br i1 %cond1, label %e1_2, label %e1_3
e1_2:
  br label %b2
e1_3:
  br label %b3
; block ()
b2:
  %b2v0 = sub i32 42, 0 ; status 42
  br label %e2_4
e2_4:
  br label %b4
; block ()
b3:
  %b3v0 = sub i32 7, 0 ; status 7
  br label %e3_4
e3_4:
  br label %b4
; block (Status)
b4:
  %b4v0 = phi i32 [ %b2v0, %e2_4 ], [ %b3v0, %e3_4 ]
  br label %e4_6
e4_6:
  br label %b6
; block ()
b5:
  %b5v0 = sub i32 9, 0 ; status 9
  br label %e5_6
e5_6:
  br label %b6
; block (Status)
b6:
  %b6v0 = phi i32 [ %b4v0, %e4_6 ], [ %b5v0, %e5_6 ]
  ret i32 %b6v0
}
define i32 @main() {
entry:
  %status = call i32 @vq_f4()
  ret i32 %status
}
