target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare void @vastitas_print_v1(ptr, i64, i32, ptr, i32)
declare i32 @vastitas_output_finish_v1(i32)
@show1 = private constant [27 x i8] c"\69\6E\63\72\65\6D\65\6E\74\28\69\6E\74\28\67\65\6F\3A\3A\64\69\6D\28\59\29\29\29"
declare void @vastitas_initialize_primitives_v1()
declare i32 @vastitas_exit_status_v1(ptr)
declare void @vastitas_retain_v1(ptr)
declare void @vastitas_release_v1(ptr)
declare ptr @vastitas_int_decimal_v1(ptr)
declare ptr @vastitas_int_add_v1(ptr, ptr)
declare ptr @vastitas_nat_decimal_v1(ptr)
declare ptr @vastitas_nat_to_int_v1(ptr)
@p0 = private constant [2 x i8] c"0\00"
@p1 = private constant [2 x i8] c"2\00"
@p2 = private constant [2 x i8] c"3\00"
@p3 = private constant [2 x i8] c"4\00"
@p4 = private constant [2 x i8] c"6\00"
@p5 = private constant [3 x i8] c"49\00"
@p6 = private constant [3 x i8] c"50\00"
@p7 = private constant [5 x i8] c"51 0\00"
declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_nat_v1(ptr, i32, ...)
; flow -> Indexed
define internal ptr @vq_f0(ptr %b0v0) {
; block (Nat)
b0:
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 1, i32 1, ptr %b0v0)
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 6, ptr %b0v1)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 2, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v1)
  ret ptr %b0v3
}
; flow -> Int
@c1_0_1 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f1(ptr %b0v0) {
; block (Int)
b0:
  %b0v1 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_1)
  %b0v2 = call ptr @vastitas_int_add_v1(ptr %b0v0, ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
@c2_0_0 = private constant [3 x i8] c"41\00"
@c2_1_1 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f2() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_nat_decimal_v1(ptr @c2_0_0)
  %b0v1 = call ptr @vq_f0(ptr %b0v0)
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 1, i32 6, ptr %b0v1)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 2, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 1, i32 6, ptr %b0v2)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v3)
  %b0v6 = add i32 0, 0
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_nat_v1(ptr @p3, i32 1, i32 6, ptr %b0v2)
  %b0v8 = call ptr @vastitas_nat_to_int_v1(ptr %b0v7)
  %b0v9 = call ptr @vq_f1(ptr %b0v8)
  br label %e0_1
e0_1:
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v0)
  br label %b1
; block (Int)
b1:
  %b1v0 = phi ptr [ %b0v9, %e0_1 ]
  call void @vastitas_print_v1(ptr @show1, i64 27, i32 0, ptr %b1v0, i32 0)
  %b1v1 = call ptr @vastitas_int_decimal_v1(ptr @c2_1_1)
  call void @vastitas_release_v1(ptr %b1v0)
  ret ptr %b1v1
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f2()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  %final = call i32 @vastitas_output_finish_v1(i32 %status)
  ret i32 %final
}
