target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare void @vastitas_initialize_v1()
declare i32 @vastitas_exit_status_v1(ptr)
declare void @vastitas_retain_v1(ptr)
declare void @vastitas_release_v1(ptr)
declare ptr @vastitas_int_add_v1(ptr, ptr)
declare ptr @vastitas_int_decimal_v1(ptr)
; flow -> Int
define internal ptr @vq_f0(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vastitas_int_add_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
@c1_0_0 = private constant [3 x i8] c"40\00"
@c1_0_1 = private constant [2 x i8] c"2\00"
define internal ptr @vq_f1() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_0)
  %b0v1 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_1)
  %b0v2 = call ptr @vq_f0(ptr %b0v0, ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v0)
  ret ptr %b0v2
}
; flow -> Int
@c2_0_2 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f2(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_2)
  ret ptr %b0v2
}
; flow -> Int
@c3_0_2 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f3(ptr %b0v0, ptr %b0v1) {
; block (Nat, Int)
b0:
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_2)
  ret ptr %b0v2
}
; flow -> Int
@c4_0_2 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f4(ptr %b0v0, ptr %b0v1) {
; block (Int, Nat)
b0:
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c4_0_2)
  ret ptr %b0v2
}
; flow -> Int
@c5_0_2 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f5(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c5_0_2)
  ret ptr %b0v2
}
define i32 @main() {
entry:
  call void @vastitas_initialize_v1()
  %result = call ptr @vq_f1()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  ret i32 %status
}
