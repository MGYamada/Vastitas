target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

; table 6 6
@vq_t0 = private unnamed_addr constant [37 x i32] [i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 1, i32 0, i32 4, i32 5, i32 2, i32 3, i32 2, i32 3, i32 0, i32 1, i32 5, i32 4, i32 3, i32 2, i32 5, i32 4, i32 0, i32 1, i32 4, i32 5, i32 1, i32 0, i32 3, i32 2, i32 5, i32 4, i32 3, i32 2, i32 1, i32 0, i32 4294967295]
; flow -> Finite
; public composeArrow
define i32 @vq_f0(i32 %b0v0, i32 %b0v1) {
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
