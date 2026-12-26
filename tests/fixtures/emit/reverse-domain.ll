target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare void @vastitas_initialize_primitives_v1()
declare i32 @vastitas_exit_status_v1(ptr)
declare void @vastitas_retain_v1(ptr)
declare void @vastitas_release_v1(ptr)
declare ptr @vastitas_int_decimal_v1(ptr)
declare ptr @vastitas_int_pair_first_v1(ptr)
declare i32 @vastitas_int_eq_v1(ptr, ptr)
declare ptr @vastitas_int_pair_second_v1(ptr)
declare ptr @vastitas_int_add_v1(ptr, ptr)
@p0 = private constant [3 x i8] c"15\00"
@p1 = private constant [3 x i8] c"17\00"
@p2 = private constant [3 x i8] c"25\00"
@p3 = private constant [3 x i8] c"26\00"
@p4 = private constant [3 x i8] c"27\00"
@p5 = private constant [3 x i8] c"21\00"
@p6 = private constant [3 x i8] c"20\00"
@p7 = private constant [5 x i8] c"24 0\00"
@p8 = private constant [19 x i8] c"14 1 0 1 1 1 2 1 1\00"
@p9 = private constant [19 x i8] c"14 1 0 1 1 1 1 3 1\00"
@p10 = private constant [19 x i8] c"14 1 0 1 1 1 1 2 1\00"
@p11 = private constant [3 x i8] c"19\00"
@p12 = private constant [19 x i8] c"48 1 1 1 1 1 0 2 1\00"
declare i32 @vastitas_primitive_bool_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_pair_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)
; flow -> Int
@c0_1_0 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f0(i32 %b0v0, ptr %b0v1) {
; block (Bool, Int)
b0:
  %cond0 = icmp ne i32 %b0v0, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  br label %b1
e0_2:
  call void @vastitas_retain_v1(ptr %b0v1)
  br label %b2
; block ()
b1:
  %b1v0 = call ptr @vastitas_int_decimal_v1(ptr @c0_1_0)
  br label %e1_3
e1_3:
  br label %b3
; block (Int)
b2:
  %b2v0 = phi ptr [ %b0v1, %e0_2 ]
  br label %e2_3
e2_3:
  br label %b3
; block (Int)
b3:
  %b3v0 = phi ptr [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]
  ret ptr %b3v0
}
; flow -> Bool
@c1_0_10 = private constant [2 x i8] c"1\00"
define internal i32 @vq_f1(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Int)
b0:
  %b0v3 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p5, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p7, i32 1, i32 6, ptr %b0v0)
  %b0v5 = call ptr @vastitas_int_pair_first_v1(ptr %b0v4)
  %b0v6 = call i32 @vastitas_int_eq_v1(ptr %b0v5, ptr %b0v2)
  %b0v7 = and i32 %b0v3, %b0v6
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p7, i32 1, i32 6, ptr %b0v0)
  %b0v9 = call ptr @vastitas_int_pair_second_v1(ptr %b0v8)
  %b0v10 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_10)
  %b0v11 = call i32 @vastitas_int_eq_v1(ptr %b0v9, ptr %b0v10)
  %b0v12 = and i32 %b0v7, %b0v11
  call void @vastitas_release_v1(ptr %b0v10)
  call void @vastitas_release_v1(ptr %b0v9)
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  ret i32 %b0v12
}
; flow -> Int
@c2_0_0 = private constant [2 x i8] c"2\00"
@c2_0_2 = private constant [3 x i8] c"12\00"
@c2_0_4 = private constant [2 x i8] c"1\00"
@c2_0_10 = private constant [3 x i8] c"12\00"
@c2_0_12 = private constant [2 x i8] c"2\00"
@c2_0_18 = private constant [3 x i8] c"12\00"
@c2_0_20 = private constant [2 x i8] c"4\00"
@c2_0_23 = private constant [2 x i8] c"4\00"
@c2_0_25 = private constant [2 x i8] c"1\00"
@c2_0_30 = private constant [2 x i8] c"2\00"
@c2_0_32 = private constant [2 x i8] c"8\00"
@c2_0_39 = private constant [3 x i8] c"12\00"
@c2_0_41 = private constant [3 x i8] c"16\00"
@c2_0_44 = private constant [3 x i8] c"42\00"
define internal ptr @vq_f2() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_0)
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v0)
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_2)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_4)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 2, i32 6, ptr %b0v3, i32 0, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v7)
  %b0v9 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 3, i32 6, ptr %b0v8, i32 6, ptr %b0v1, i32 6, ptr %b0v5)
  %b0v10 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_10)
  %b0v11 = call i32 @vq_f1(ptr %b0v9, ptr %b0v1, ptr %b0v10)
  %b0v12 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_12)
  %b0v13 = call ptr @vq_f0(i32 %b0v11, ptr %b0v12)
  %b0v14 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v15 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v16 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v14, i32 6, ptr %b0v15)
  %b0v17 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v16, i32 6, ptr %b0v1)
  %b0v18 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_18)
  %b0v19 = call i32 @vq_f1(ptr %b0v17, ptr %b0v1, ptr %b0v18)
  %b0v20 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_20)
  %b0v21 = call ptr @vq_f0(i32 %b0v19, ptr %b0v20)
  %b0v22 = call ptr @vastitas_int_add_v1(ptr %b0v13, ptr %b0v21)
  %b0v23 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_23)
  %b0v24 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v23)
  %b0v25 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_25)
  %b0v26 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 2, i32 6, ptr %b0v24, i32 0, ptr %b0v25)
  %b0v27 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 0)
  %b0v28 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 2, i32 6, ptr %b0v27, i32 6, ptr %b0v1)
  %b0v29 = call ptr @vq_f3(ptr %b0v1, ptr %b0v28, ptr %b0v26)
  %b0v30 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_30)
  %b0v31 = call i32 @vq_f1(ptr %b0v29, ptr %b0v1, ptr %b0v30)
  %b0v32 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_32)
  %b0v33 = call ptr @vq_f0(i32 %b0v31, ptr %b0v32)
  %b0v34 = call ptr @vastitas_int_add_v1(ptr %b0v22, ptr %b0v33)
  %b0v35 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v36 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v37 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v35, i32 6, ptr %b0v36)
  %b0v38 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 3, i32 6, ptr %b0v37, i32 6, ptr %b0v1, i32 6, ptr %b0v5)
  %b0v39 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_39)
  %b0v40 = call i32 @vq_f1(ptr %b0v38, ptr %b0v1, ptr %b0v39)
  %b0v41 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_41)
  %b0v42 = call ptr @vq_f0(i32 %b0v40, ptr %b0v41)
  %b0v43 = call ptr @vastitas_int_add_v1(ptr %b0v34, ptr %b0v42)
  %b0v44 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_44)
  %b0v45 = call ptr @vastitas_int_add_v1(ptr %b0v43, ptr %b0v44)
  call void @vastitas_release_v1(ptr %b0v44)
  call void @vastitas_release_v1(ptr %b0v43)
  call void @vastitas_release_v1(ptr %b0v42)
  call void @vastitas_release_v1(ptr %b0v41)
  call void @vastitas_release_v1(ptr %b0v39)
  call void @vastitas_release_v1(ptr %b0v38)
  call void @vastitas_release_v1(ptr %b0v37)
  call void @vastitas_release_v1(ptr %b0v36)
  call void @vastitas_release_v1(ptr %b0v35)
  call void @vastitas_release_v1(ptr %b0v34)
  call void @vastitas_release_v1(ptr %b0v33)
  call void @vastitas_release_v1(ptr %b0v32)
  call void @vastitas_release_v1(ptr %b0v30)
  call void @vastitas_release_v1(ptr %b0v29)
  call void @vastitas_release_v1(ptr %b0v28)
  call void @vastitas_release_v1(ptr %b0v27)
  call void @vastitas_release_v1(ptr %b0v26)
  call void @vastitas_release_v1(ptr %b0v25)
  call void @vastitas_release_v1(ptr %b0v24)
  call void @vastitas_release_v1(ptr %b0v23)
  call void @vastitas_release_v1(ptr %b0v22)
  call void @vastitas_release_v1(ptr %b0v21)
  call void @vastitas_release_v1(ptr %b0v20)
  call void @vastitas_release_v1(ptr %b0v18)
  call void @vastitas_release_v1(ptr %b0v17)
  call void @vastitas_release_v1(ptr %b0v16)
  call void @vastitas_release_v1(ptr %b0v15)
  call void @vastitas_release_v1(ptr %b0v14)
  call void @vastitas_release_v1(ptr %b0v13)
  call void @vastitas_release_v1(ptr %b0v12)
  call void @vastitas_release_v1(ptr %b0v10)
  call void @vastitas_release_v1(ptr %b0v9)
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v0)
  ret ptr %b0v45
}
; flow -> Indexed
define internal ptr @vq_f3(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f2()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  ret i32 %status
}
