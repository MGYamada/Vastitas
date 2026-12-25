target triple = "\78\38\36\5F\36\34\2D\75\6E\6B\6E\6F\77\6E\2D\6C\69\6E\75\78\2D\67\6E\75"
target datalayout = "\65\2D\6D\3A\65\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\66\38\30\3A\31\32\38\2D\6E\38\3A\31\36\3A\33\32\3A\36\34\2D\53\31\32\38"

; table 2
@vq_t0 = private unnamed_addr constant [3 x i32] [i32 0, i32 1, i32 4294967295]
; table 2 2
@vq_t1 = private unnamed_addr constant [5 x i32] [i32 0, i32 1, i32 1, i32 0, i32 4294967295]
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
  %ok0_2_0 = icmp ult i32 %b0v1, 2
  %row0_2 = select i1 %ok0_2_0, i32 %b0v1, i32 2
  %cell0_2 = getelementptr i32, ptr @vq_t0, i32 %row0_2
  %b0v2 = load i32, ptr %cell0_2
  %b0v3 = sub i32 1, 0
  %ok0_4_0 = icmp ult i32 %b0v3, 2
  %ok0_4_1 = icmp ult i32 %b0v2, 2
  %in0_4_1 = and i1 %ok0_4_0, %ok0_4_1
  %base0_4_1 = mul i32 %b0v3, 2
  %index0_4_1 = add i32 %base0_4_1, %b0v2
  %row0_4 = select i1 %in0_4_1, i32 %index0_4_1, i32 4
  %cell0_4 = getelementptr i32, ptr @vq_t1, i32 %row0_4
  %b0v4 = load i32, ptr %cell0_4
  %ok0_5_0 = icmp ult i32 %b0v4, 2
  %ok0_5_1 = icmp ult i32 %b0v0, 2
  %in0_5_1 = and i1 %ok0_5_0, %ok0_5_1
  %base0_5_1 = mul i32 %b0v4, 2
  %index0_5_1 = add i32 %base0_5_1, %b0v0
  %row0_5 = select i1 %in0_5_1, i32 %index0_5_1, i32 4
  %cell0_5 = getelementptr i32, ptr @vq_t1, i32 %row0_5
  %b0v5 = load i32, ptr %cell0_5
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
