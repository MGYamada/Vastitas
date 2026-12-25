target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare void @vastitas_retain_v1(ptr)
declare void @vastitas_release_v1(ptr)
declare ptr @vastitas_int_decimal_v1(ptr)
declare ptr @vastitas_int_sub_v1(ptr, ptr)
declare i32 @vastitas_int_le_v1(ptr, ptr)
; flow -> Bool
; public before
@c0_0_2 = private constant [4 x i8] c"256\00"
define i32 @vq_f0(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c0_0_2)
  %b0v3 = call ptr @vastitas_int_sub_v1(ptr %b0v0, ptr %b0v2)
  %b0v4 = call i32 @vastitas_int_le_v1(ptr %b0v3, ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret i32 %b0v4
}
