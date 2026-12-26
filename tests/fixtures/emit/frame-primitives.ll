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
@p0 = private constant [3 x i8] c"17\00"
@p1 = private constant [3 x i8] c"22\00"
@p2 = private constant [48 x i8] c"32 2 2 1 2 0 0 1 1 1 2 0 0 -1 2 2 0 1 2 0 0 1 2\00"
@p3 = private constant [47 x i8] c"33 2 2 1 2 0 0 1 1 1 2 0 0 1 1 2 0 1 2 0 0 2 1\00"
@p4 = private constant [47 x i8] c"34 2 2 1 2 0 0 1 1 1 2 1 0 1 1 2 0 1 2 0 0 1 1\00"
@p5 = private constant [48 x i8] c"35 2 2 1 2 0 0 1 1 1 2 0 0 -1 2 2 0 1 2 0 0 1 2\00"
@p6 = private constant [3 x i8] c"20\00"
@p7 = private constant [61 x i8] c"36 2 2 1 2 0 0 1 1 1 2 0 0 1 1 2 0 1 2 0 0 2 1 1 1 1 1 0 1 2\00"
@p8 = private constant [61 x i8] c"36 2 2 1 2 0 0 1 1 1 2 1 0 1 1 2 0 1 2 0 0 1 1 1 1 1 1 0 1 2\00"
@p9 = private constant [92 x i8] c"37 2 2 1 2 0 0 1 1 1 2 1 0 1 1 2 0 1 2 0 0 1 1 2 2 1 2 0 0 1 1 1 2 0 0 -1 2 2 0 1 2 0 0 1 2\00"
@p10 = private constant [3 x i8] c"38\00"
@p11 = private constant [3 x i8] c"39\00"
@p12 = private constant [3 x i8] c"40\00"
@p13 = private constant [3 x i8] c"23\00"
@p14 = private constant [5 x i8] c"24 0\00"
@p15 = private constant [7 x i8] c"41 0 1\00"
@p16 = private constant [3 x i8] c"42\00"
@p17 = private constant [3 x i8] c"42\00"
@p18 = private constant [3 x i8] c"21\00"
@p19 = private constant [31 x i8] c"14 2 0 1 2 2 2 0 1 1 2 0 1 1 1\00"
@p20 = private constant [3 x i8] c"19\00"
@p21 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p22 = private constant [3 x i8] c"20\00"
declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_pair_v1(ptr, i32, ...)
declare i32 @vastitas_primitive_bool_v1(ptr, i32, ...)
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
@c1_0_5 = private constant [2 x i8] c"1\00"
define internal i32 @vq_f1(ptr %b0v0, ptr %b0v1) {
; block (Pair<Int>, Int)
b0:
  %b0v2 = call ptr @vastitas_int_pair_first_v1(ptr %b0v0)
  %b0v3 = call i32 @vastitas_int_eq_v1(ptr %b0v2, ptr %b0v1)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v0)
  %b0v5 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_5)
  %b0v6 = call i32 @vastitas_int_eq_v1(ptr %b0v4, ptr %b0v5)
  %b0v7 = and i32 %b0v3, %b0v6
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v2)
  ret i32 %b0v7
}
; flow -> Int
@c2_0_0 = private constant [2 x i8] c"1\00"
@c2_0_1 = private constant [2 x i8] c"2\00"
@c2_0_3 = private constant [2 x i8] c"1\00"
@c2_0_4 = private constant [2 x i8] c"2\00"
@c2_0_10 = private constant [2 x i8] c"1\00"
@c2_0_14 = private constant [3 x i8] c"42\00"
@c2_0_16 = private constant [2 x i8] c"2\00"
@c2_0_22 = private constant [2 x i8] c"1\00"
@c2_0_28 = private constant [2 x i8] c"2\00"
@c2_0_32 = private constant [2 x i8] c"8\00"
@c2_0_37 = private constant [2 x i8] c"8\00"
@c2_0_40 = private constant [2 x i8] c"4\00"
@c2_0_45 = private constant [2 x i8] c"8\00"
@c2_0_51 = private constant [2 x i8] c"2\00"
@c2_0_53 = private constant [3 x i8] c"16\00"
@c2_0_63 = private constant [3 x i8] c"32\00"
define internal ptr @vq_f2() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_0)
  %b0v1 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_1)
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 0, ptr %b0v0, i32 0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_3)
  %b0v4 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_4)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 3, i32 6, ptr %b0v2, i32 0, ptr %b0v3, i32 0, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 1, i32 6, ptr %b0v5)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 1, i32 6, ptr %b0v6)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 0)
  %b0v9 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p20, i32 2, i32 6, ptr %b0v8, i32 6, ptr %b0v2)
  %b0v10 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_10)
  %b0v11 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v9, i32 0, ptr %b0v10)
  %b0v12 = call ptr @vq_f3(ptr %b0v2, ptr %b0v9, ptr %b0v11)
  %b0v13 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 1, i32 6, ptr %b0v12)
  %b0v14 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_14)
  %b0v15 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p14, i32 1, i32 6, ptr %b0v7)
  %b0v16 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_16)
  %b0v17 = call i32 @vq_f1(ptr %b0v15, ptr %b0v16)
  %b0v18 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v7, i32 6, ptr %b0v2)
  %b0v19 = and i32 %b0v17, %b0v18
  %b0v20 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v5, i32 6, ptr %b0v2)
  %b0v21 = and i32 %b0v19, %b0v20
  %b0v22 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_22)
  %b0v23 = call ptr @vq_f0(i32 %b0v21, ptr %b0v22)
  %b0v24 = call ptr @vastitas_int_add_v1(ptr %b0v14, ptr %b0v23)
  %b0v25 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 1, i32 6, ptr %b0v2)
  %b0v26 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 2, i32 6, ptr %b0v25, i32 6, ptr %b0v5)
  %b0v27 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p17, i32 2, i32 6, ptr %b0v26, i32 6, ptr %b0v7)
  %b0v28 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_28)
  %b0v29 = call ptr @vq_f0(i32 %b0v27, ptr %b0v28)
  %b0v30 = call ptr @vastitas_int_add_v1(ptr %b0v24, ptr %b0v29)
  %b0v31 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p13, i32 2, i32 6, ptr %b0v13, i32 6, ptr %b0v7)
  %b0v32 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_32)
  %b0v33 = call i32 @vq_f1(ptr %b0v31, ptr %b0v32)
  %b0v34 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 1, i32 6, ptr %b0v2)
  %b0v35 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 2, i32 6, ptr %b0v34, i32 6, ptr %b0v13)
  %b0v36 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p13, i32 2, i32 6, ptr %b0v35, i32 6, ptr %b0v5)
  %b0v37 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_37)
  %b0v38 = call i32 @vq_f1(ptr %b0v36, ptr %b0v37)
  %b0v39 = and i32 %b0v33, %b0v38
  %b0v40 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_40)
  %b0v41 = call ptr @vq_f0(i32 %b0v39, ptr %b0v40)
  %b0v42 = call ptr @vastitas_int_add_v1(ptr %b0v30, ptr %b0v41)
  %b0v43 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 1, i32 6, ptr %b0v13)
  %b0v44 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p1, i32 2, i32 6, ptr %b0v43, i32 6, ptr %b0v12)
  %b0v45 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_45)
  %b0v46 = call ptr @vq_f0(i32 %b0v44, ptr %b0v45)
  %b0v47 = call ptr @vastitas_int_add_v1(ptr %b0v42, ptr %b0v46)
  %b0v48 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 0)
  %b0v49 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 2, i32 6, ptr %b0v48, i32 6, ptr %b0v2)
  %b0v50 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p15, i32 1, i32 6, ptr %b0v49)
  %b0v51 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_51)
  %b0v52 = call i32 @vq_f1(ptr %b0v50, ptr %b0v51)
  %b0v53 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_53)
  %b0v54 = call ptr @vq_f0(i32 %b0v52, ptr %b0v53)
  %b0v55 = call ptr @vastitas_int_add_v1(ptr %b0v47, ptr %b0v54)
  %b0v56 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 0)
  %b0v57 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 2, i32 6, ptr %b0v56, i32 6, ptr %b0v2)
  %b0v58 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 1, i32 6, ptr %b0v2)
  %b0v59 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 2, i32 6, ptr %b0v57, i32 6, ptr %b0v58)
  %b0v60 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 0)
  %b0v61 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 2, i32 6, ptr %b0v60, i32 6, ptr %b0v2)
  %b0v62 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p16, i32 2, i32 6, ptr %b0v59, i32 6, ptr %b0v61)
  %b0v63 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_63)
  %b0v64 = call ptr @vq_f0(i32 %b0v62, ptr %b0v63)
  %b0v65 = call ptr @vastitas_int_add_v1(ptr %b0v55, ptr %b0v64)
  call void @vastitas_release_v1(ptr %b0v64)
  call void @vastitas_release_v1(ptr %b0v63)
  call void @vastitas_release_v1(ptr %b0v61)
  call void @vastitas_release_v1(ptr %b0v60)
  call void @vastitas_release_v1(ptr %b0v59)
  call void @vastitas_release_v1(ptr %b0v58)
  call void @vastitas_release_v1(ptr %b0v57)
  call void @vastitas_release_v1(ptr %b0v56)
  call void @vastitas_release_v1(ptr %b0v55)
  call void @vastitas_release_v1(ptr %b0v54)
  call void @vastitas_release_v1(ptr %b0v53)
  call void @vastitas_release_v1(ptr %b0v51)
  call void @vastitas_release_v1(ptr %b0v50)
  call void @vastitas_release_v1(ptr %b0v49)
  call void @vastitas_release_v1(ptr %b0v48)
  call void @vastitas_release_v1(ptr %b0v47)
  call void @vastitas_release_v1(ptr %b0v46)
  call void @vastitas_release_v1(ptr %b0v45)
  call void @vastitas_release_v1(ptr %b0v43)
  call void @vastitas_release_v1(ptr %b0v42)
  call void @vastitas_release_v1(ptr %b0v41)
  call void @vastitas_release_v1(ptr %b0v40)
  call void @vastitas_release_v1(ptr %b0v37)
  call void @vastitas_release_v1(ptr %b0v36)
  call void @vastitas_release_v1(ptr %b0v35)
  call void @vastitas_release_v1(ptr %b0v34)
  call void @vastitas_release_v1(ptr %b0v32)
  call void @vastitas_release_v1(ptr %b0v31)
  call void @vastitas_release_v1(ptr %b0v30)
  call void @vastitas_release_v1(ptr %b0v29)
  call void @vastitas_release_v1(ptr %b0v28)
  call void @vastitas_release_v1(ptr %b0v26)
  call void @vastitas_release_v1(ptr %b0v25)
  call void @vastitas_release_v1(ptr %b0v24)
  call void @vastitas_release_v1(ptr %b0v23)
  call void @vastitas_release_v1(ptr %b0v22)
  call void @vastitas_release_v1(ptr %b0v16)
  call void @vastitas_release_v1(ptr %b0v15)
  call void @vastitas_release_v1(ptr %b0v14)
  call void @vastitas_release_v1(ptr %b0v13)
  call void @vastitas_release_v1(ptr %b0v12)
  call void @vastitas_release_v1(ptr %b0v11)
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
  ret ptr %b0v65
}
; flow -> Indexed
define internal ptr @vq_f3(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f2()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  ret i32 %status
}
