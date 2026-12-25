target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

; table 1 : 0
define internal i32 @vq_t0(i32 %x) {
start:
  switch i32 %x, label %miss [ i32 0, label %case0 ]
case0:
  ret i32 0
miss:
  ret i32 4294967295
}
; table 1 1 : 0
define internal i32 @vq_t1(i32 %x, i32 %y) {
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
; flow -> Finite
define internal i32 @vq_f0(i32 %b0v0) {
; block (Finite)
b0:
  %b0v1 = call i32 @vq_t0(i32 %b0v0)
  ret i32 %b0v1
}
; flow -> Finite
define internal i32 @vq_f1() {
; block ()
b0:
  %b0v0 = sub i32 0, 0
  ret i32 %b0v0
}
; flow -> Finite
define internal i32 @vq_f2(i32 %b0v0, i32 %b0v1) {
; block (Finite, Finite)
b0:
  %b0v2 = call i32 @vq_t0(i32 %b0v1)
  %b0v3 = sub i32 0, 0
  %b0v4 = call i32 @vq_t1(i32 %b0v3, i32 %b0v2)
  %b0v5 = call i32 @vq_t2(i32 %b0v4, i32 %b0v0)
  ret i32 %b0v5
}
; flow -> Finite
define internal i32 @vq_f3(i32 %b0v0, i32 %b0v1) {
; block (Finite, Finite)
b0:
  %b0v2 = call i32 @vq_t0(i32 %b0v0)
  %b0v3 = sub i32 0, 0
  %b0v4 = call i32 @vq_t1(i32 %b0v3, i32 %b0v2)
  %b0v5 = call i32 @vq_t2(i32 %b0v4, i32 %b0v1)
  ret i32 %b0v5
}
; flow -> Finite
define internal i32 @vq_f4(i32 %b0v0) {
; block (Finite)
b0:
  %b0v1 = sub i32 0, 0
  %b0v2 = call i32 @vq_t1(i32 %b0v1, i32 %b0v0)
  ret i32 %b0v2
}
; flow -> Status
define internal i32 @vq_f5() {
; block ()
b0:
  %b0v0 = call i32 @vq_f1()
  %b0v1 = sub i32 0, 0
  %b0v2 = call i32 @vq_f2(i32 %b0v0, i32 %b0v1)
  %b0v3 = sub i32 0, 0
  %b0v4 = call i32 @vq_f3(i32 %b0v3, i32 %b0v0)
  %b0v5 = sub i32 0, 0
  %b0v6 = call i32 @vq_f4(i32 %b0v5)
  %b0v7 = sub i32 0, 0
  %cmp0_8 = icmp eq i32 %b0v0, %b0v7 ; finite
  %b0v8 = zext i1 %cmp0_8 to i32
  %b0v9 = sub i32 0, 0
  %cmp0_10 = icmp eq i32 %b0v2, %b0v9 ; finite
  %b0v10 = zext i1 %cmp0_10 to i32
  %b0v11 = and i32 %b0v8, %b0v10
  %cmp0_12 = icmp eq i32 %b0v4, %b0v2 ; finite
  %b0v12 = zext i1 %cmp0_12 to i32
  %b0v13 = and i32 %b0v11, %b0v12
  %b0v14 = sub i32 0, 0
  %cmp0_15 = icmp eq i32 %b0v6, %b0v14 ; finite
  %b0v15 = zext i1 %cmp0_15 to i32
  %b0v16 = and i32 %b0v13, %b0v15
  %b0v17 = sub i32 0, 0
  %b0v18 = call i32 @vq_f0(i32 %b0v17)
  %b0v19 = sub i32 0, 0
  %cmp0_20 = icmp eq i32 %b0v18, %b0v19 ; finite
  %b0v20 = zext i1 %cmp0_20 to i32
  %b0v21 = and i32 %b0v16, %b0v20
  %cond0 = icmp ne i32 %b0v21, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  br label %b1
e0_2:
  br label %b2
; block ()
b1:
  %b1v0 = sub i32 0, 0 ; status 0
  br label %e1_3
e1_3:
  br label %b3
; block ()
b2:
  %b2v0 = sub i32 1, 0 ; status 1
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
  %status = call i32 @vq_f5()
  ret i32 %status
}
