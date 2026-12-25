target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

; table 6 6
@vq_t0 = private unnamed_addr constant [37 x i32] [i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 1, i32 0, i32 3, i32 2, i32 5, i32 4, i32 2, i32 4, i32 0, i32 5, i32 1, i32 3, i32 3, i32 5, i32 1, i32 4, i32 0, i32 2, i32 4, i32 2, i32 5, i32 0, i32 3, i32 1, i32 5, i32 3, i32 4, i32 1, i32 2, i32 0, i32 4294967295]
; table 6 6
@vq_t1 = private unnamed_addr constant [37 x i32] [i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 1, i32 0, i32 4, i32 5, i32 2, i32 3, i32 2, i32 3, i32 0, i32 1, i32 5, i32 4, i32 3, i32 2, i32 5, i32 4, i32 0, i32 1, i32 4, i32 5, i32 1, i32 0, i32 3, i32 2, i32 5, i32 4, i32 3, i32 2, i32 1, i32 0, i32 4294967295]
; table 6
@vq_t2 = private unnamed_addr constant [7 x i32] [i32 0, i32 1, i32 2, i32 4, i32 3, i32 5, i32 4294967295]
; flow -> Finite
define internal i32 @vq_f0(i32 %b0v0, i32 %b0v1) {
; block (Finite, Finite)
b0:
  %ok0_2_0 = icmp ult i32 %b0v0, 6
  %ok0_2_1 = icmp ult i32 %b0v1, 6
  %in0_2_1 = and i1 %ok0_2_0, %ok0_2_1
  %base0_2_1 = mul i32 %b0v0, 6
  %index0_2_1 = add i32 %base0_2_1, %b0v1
  %row0_2 = select i1 %in0_2_1, i32 %index0_2_1, i32 36
  %cell0_2 = getelementptr i32, ptr @vq_t0, i32 %row0_2
  %b0v2 = load i32, ptr %cell0_2
  ret i32 %b0v2
}
; flow -> Finite
define internal i32 @vq_f1(i32 %b0v0, i32 %b0v1) {
; block (Finite, Finite)
b0:
  %ok0_2_0 = icmp ult i32 %b0v0, 6
  %ok0_2_1 = icmp ult i32 %b0v1, 6
  %in0_2_1 = and i1 %ok0_2_0, %ok0_2_1
  %base0_2_1 = mul i32 %b0v0, 6
  %index0_2_1 = add i32 %base0_2_1, %b0v1
  %row0_2 = select i1 %in0_2_1, i32 %index0_2_1, i32 36
  %cell0_2 = getelementptr i32, ptr @vq_t1, i32 %row0_2
  %b0v2 = load i32, ptr %cell0_2
  ret i32 %b0v2
}
; flow -> Status
define internal i32 @vq_f2() {
; block ()
b0:
  %b0v0 = sub i32 1, 0
  %b0v1 = sub i32 2, 0
  %b0v2 = call i32 @vq_f0(i32 %b0v0, i32 %b0v1)
  %b0v3 = sub i32 1, 0
  %b0v4 = sub i32 2, 0
  %b0v5 = call i32 @vq_f1(i32 %b0v3, i32 %b0v4)
  %b0v6 = sub i32 3, 0
  %ok0_7_0 = icmp ult i32 %b0v6, 6
  %row0_7 = select i1 %ok0_7_0, i32 %b0v6, i32 6
  %cell0_7 = getelementptr i32, ptr @vq_t2, i32 %row0_7
  %b0v7 = load i32, ptr %cell0_7
  %b0v8 = sub i32 3, 0
  %cmp0_9 = icmp eq i32 %b0v2, %b0v8 ; finite
  %b0v9 = zext i1 %cmp0_9 to i32
  %b0v10 = sub i32 4, 0
  %cmp0_11 = icmp eq i32 %b0v5, %b0v10 ; finite
  %b0v11 = zext i1 %cmp0_11 to i32
  %b0v12 = and i32 %b0v9, %b0v11
  %b0v13 = sub i32 4, 0
  %cmp0_14 = icmp eq i32 %b0v7, %b0v13 ; finite
  %b0v14 = zext i1 %cmp0_14 to i32
  %b0v15 = and i32 %b0v12, %b0v14
  %cond0 = icmp ne i32 %b0v15, 0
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
  %status = call i32 @vq_f2()
  ret i32 %status
}
