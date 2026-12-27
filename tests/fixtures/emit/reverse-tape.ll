target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare void @vastitas_print_v1(ptr, i64, i32, ptr, i32)
declare i32 @vastitas_output_finish_v1(i32)
@show1 = private constant [8 x i8] c"\66\61\69\6C\75\72\65\73"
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
@p2 = private constant [3 x i8] c"28\00"
@p3 = private constant [3 x i8] c"29\00"
@p4 = private constant [3 x i8] c"21\00"
@p5 = private constant [3 x i8] c"22\00"
@p6 = private constant [3 x i8] c"20\00"
@p7 = private constant [5 x i8] c"24 0\00"
@p8 = private constant [29 x i8] c"14 1 0 2 1 1 1 1 1 1 1 2 1 1\00"
@p9 = private constant [31 x i8] c"14 2 0 1 2 2 2 0 1 1 2 0 1 1 1\00"
@p10 = private constant [19 x i8] c"14 1 0 1 1 1 1 6 1\00"
@p11 = private constant [3 x i8] c"19\00"
@p12 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p13 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p14 = private constant [3 x i8] c"19\00"
@p15 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p16 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p17 = private constant [3 x i8] c"19\00"
@p18 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p19 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p20 = private constant [3 x i8] c"19\00"
@p21 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p22 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)
declare i32 @vastitas_primitive_bool_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_pair_v1(ptr, i32, ...)
; flow -> Indexed
define internal ptr @vq_f0(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Indexed
define internal ptr @vq_f1(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Indexed
define internal ptr @vq_f2(i32 %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Bool, Indexed, Indexed)
b0:
  %cond0 = icmp ne i32 %b0v0, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  call void @vastitas_retain_v1(ptr %b0v1)
  call void @vastitas_retain_v1(ptr %b0v2)
  br label %b1
e0_2:
  call void @vastitas_retain_v1(ptr %b0v1)
  call void @vastitas_retain_v1(ptr %b0v2)
  br label %b2
; block (Indexed, Indexed)
b1:
  %b1v0 = phi ptr [ %b0v1, %e0_1 ]
  %b1v1 = phi ptr [ %b0v2, %e0_1 ]
  %b1v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b1v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b1v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b1v2, i32 6, ptr %b1v3)
  %b1v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 2, i32 6, ptr %b1v4, i32 6, ptr %b1v0)
  br label %e1_3
e1_3:
  call void @vastitas_release_v1(ptr %b1v4)
  call void @vastitas_release_v1(ptr %b1v3)
  call void @vastitas_release_v1(ptr %b1v2)
  call void @vastitas_release_v1(ptr %b1v0)
  br label %b3
; block (Indexed, Indexed)
b2:
  %b2v0 = phi ptr [ %b0v1, %e0_2 ]
  %b2v1 = phi ptr [ %b0v2, %e0_2 ]
  %b2v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 0)
  %b2v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 2, i32 6, ptr %b2v2, i32 6, ptr %b2v0)
  br label %e2_3
e2_3:
  call void @vastitas_release_v1(ptr %b2v2)
  call void @vastitas_release_v1(ptr %b2v0)
  br label %b3
; block (Indexed, Indexed)
b3:
  %b3v0 = phi ptr [ %b1v5, %e1_3 ], [ %b2v3, %e2_3 ]
  %b3v1 = phi ptr [ %b1v1, %e1_3 ], [ %b2v1, %e2_3 ]
  %b3v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b3v0, i32 6, ptr %b3v1)
  call void @vastitas_release_v1(ptr %b3v1)
  call void @vastitas_release_v1(ptr %b3v0)
  ret ptr %b3v2
}
; flow -> Indexed
define internal ptr @vq_f3(i32 %b0v0) {
; block (Bool)
b0:
  %cond0 = icmp ne i32 %b0v0, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  br label %b1
e0_2:
  br label %b2
; block ()
b1:
  %b1v0 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b1v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b1v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b1v0, i32 6, ptr %b1v1)
  br label %e1_3
e1_3:
  call void @vastitas_release_v1(ptr %b1v1)
  call void @vastitas_release_v1(ptr %b1v0)
  br label %b3
; block ()
b2:
  %b2v0 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 0)
  br label %e2_3
e2_3:
  br label %b3
; block (Indexed)
b3:
  %b3v0 = phi ptr [ %b1v2, %e1_3 ], [ %b2v0, %e2_3 ]
  ret ptr %b3v0
}
; flow -> Indexed
define internal ptr @vq_f4(i32 %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Bool, Indexed, Indexed)
b0:
  %b0v3 = call ptr @vq_f3(i32 %b0v0)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v1)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret ptr %b0v5
}
; flow -> Int
@c5_1_0 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f5(i32 %b0v0, ptr %b0v1) {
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
  %b1v0 = call ptr @vastitas_int_decimal_v1(ptr @c5_1_0)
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
@c6_0_10 = private constant [2 x i8] c"1\00"
define internal i32 @vq_f6(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Int)
b0:
  %b0v3 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p4, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p7, i32 1, i32 6, ptr %b0v0)
  %b0v5 = call ptr @vastitas_int_pair_first_v1(ptr %b0v4)
  %b0v6 = call i32 @vastitas_int_eq_v1(ptr %b0v5, ptr %b0v2)
  %b0v7 = and i32 %b0v3, %b0v6
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p7, i32 1, i32 6, ptr %b0v0)
  %b0v9 = call ptr @vastitas_int_pair_second_v1(ptr %b0v8)
  %b0v10 = call ptr @vastitas_int_decimal_v1(ptr @c6_0_10)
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
@c7_0_0 = private constant [2 x i8] c"3\00"
@c7_0_6 = private constant [3 x i8] c"18\00"
@c7_0_8 = private constant [2 x i8] c"1\00"
@c7_0_15 = private constant [3 x i8] c"18\00"
@c7_0_17 = private constant [2 x i8] c"2\00"
@c7_0_25 = private constant [3 x i8] c"18\00"
@c7_0_27 = private constant [2 x i8] c"1\00"
@c7_0_29 = private constant [3 x i8] c"12\00"
@c7_0_31 = private constant [2 x i8] c"1\00"
@c7_0_33 = private constant [3 x i8] c"24\00"
@c7_0_35 = private constant [2 x i8] c"2\00"
@c7_0_44 = private constant [2 x i8] c"4\00"
@c7_0_47 = private constant [3 x i8] c"18\00"
@c7_0_49 = private constant [2 x i8] c"3\00"
@c7_0_52 = private constant [3 x i8] c"36\00"
@c7_0_54 = private constant [2 x i8] c"8\00"
@c7_0_59 = private constant [3 x i8] c"16\00"
@c7_0_62 = private constant [3 x i8] c"17\00"
@c7_0_64 = private constant [2 x i8] c"1\00"
@c7_0_73 = private constant [3 x i8] c"32\00"
@c7_0_76 = private constant [3 x i8] c"17\00"
@c7_0_78 = private constant [2 x i8] c"1\00"
@c7_0_83 = private constant [3 x i8] c"64\00"
@c7_0_87 = private constant [3 x i8] c"12\00"
@c7_0_89 = private constant [4 x i8] c"128\00"
@c7_0_94 = private constant [3 x i8] c"12\00"
@c7_0_96 = private constant [4 x i8] c"256\00"
@c7_0_101 = private constant [2 x i8] c"6\00"
@c7_0_103 = private constant [4 x i8] c"512\00"
@c7_0_108 = private constant [3 x i8] c"12\00"
@c7_0_110 = private constant [5 x i8] c"1024\00"
@c7_0_115 = private constant [2 x i8] c"6\00"
@c7_0_117 = private constant [5 x i8] c"2048\00"
@c7_1_2 = private constant [2 x i8] c"0\00"
@c7_2_0 = private constant [2 x i8] c"0\00"
@c7_3_0 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f7() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_0)
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v0)
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v1)
  %b0v6 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_6)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v6)
  %b0v8 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_8)
  %b0v9 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 2, i32 6, ptr %b0v7, i32 0, ptr %b0v8)
  %b0v10 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v11 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 2, i32 6, ptr %b0v10, i32 6, ptr %b0v1)
  %b0v12 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v13 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 2, i32 6, ptr %b0v12, i32 6, ptr %b0v11)
  %b0v14 = call ptr @vq_f8(ptr %b0v1, ptr %b0v11, ptr %b0v13, ptr %b0v9)
  %b0v15 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_15)
  %b0v16 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v15)
  %b0v17 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_17)
  %b0v18 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 2, i32 6, ptr %b0v16, i32 0, ptr %b0v17)
  %b0v19 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v20 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 2, i32 6, ptr %b0v19, i32 6, ptr %b0v1)
  %b0v21 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v22 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 2, i32 6, ptr %b0v21, i32 6, ptr %b0v20)
  %b0v23 = call ptr @vq_f9(ptr %b0v1, ptr %b0v20, ptr %b0v22, ptr %b0v18)
  %b0v24 = call ptr @vq_f1(ptr %b0v4, ptr %b0v1)
  %b0v25 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_25)
  %b0v26 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v25)
  %b0v27 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_27)
  %b0v28 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 2, i32 6, ptr %b0v26, i32 0, ptr %b0v27)
  %b0v29 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_29)
  %b0v30 = call i32 @vq_f6(ptr %b0v14, ptr %b0v1, ptr %b0v29)
  %b0v31 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_31)
  %b0v32 = call ptr @vq_f5(i32 %b0v30, ptr %b0v31)
  %b0v33 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_33)
  %b0v34 = call i32 @vq_f6(ptr %b0v23, ptr %b0v1, ptr %b0v33)
  %b0v35 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_35)
  %b0v36 = call ptr @vq_f5(i32 %b0v34, ptr %b0v35)
  %b0v37 = call ptr @vastitas_int_add_v1(ptr %b0v32, ptr %b0v36)
  %b0v38 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v39 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 6, ptr %b0v38, i32 6, ptr %b0v1)
  %b0v40 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v41 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 6, ptr %b0v40, i32 6, ptr %b0v39)
  %b0v42 = call ptr @vq_f10(ptr %b0v1, ptr %b0v39, ptr %b0v41, ptr %b0v28)
  %b0v43 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p5, i32 2, i32 6, ptr %b0v14, i32 6, ptr %b0v42)
  %b0v44 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_44)
  %b0v45 = call ptr @vq_f5(i32 %b0v43, ptr %b0v44)
  %b0v46 = call ptr @vastitas_int_add_v1(ptr %b0v37, ptr %b0v45)
  %b0v47 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_47)
  %b0v48 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v47)
  %b0v49 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_49)
  %b0v50 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 2, i32 6, ptr %b0v48, i32 0, ptr %b0v49)
  %b0v51 = call ptr @vq_f0(ptr %b0v5, ptr %b0v50)
  %b0v52 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_52)
  %b0v53 = call i32 @vq_f6(ptr %b0v51, ptr %b0v1, ptr %b0v52)
  %b0v54 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_54)
  %b0v55 = call ptr @vq_f5(i32 %b0v53, ptr %b0v54)
  %b0v56 = call ptr @vastitas_int_add_v1(ptr %b0v46, ptr %b0v55)
  %b0v57 = call ptr @vq_f0(ptr %b0v5, ptr %b0v28)
  %b0v58 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p5, i32 2, i32 6, ptr %b0v57, i32 6, ptr %b0v14)
  %b0v59 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_59)
  %b0v60 = call ptr @vq_f5(i32 %b0v58, ptr %b0v59)
  %b0v61 = call ptr @vastitas_int_add_v1(ptr %b0v56, ptr %b0v60)
  %b0v62 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_62)
  %b0v63 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v62)
  %b0v64 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_64)
  %b0v65 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 2, i32 6, ptr %b0v63, i32 0, ptr %b0v64)
  %b0v66 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v67 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p20, i32 2, i32 6, ptr %b0v66, i32 6, ptr %b0v1)
  %b0v68 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v69 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p20, i32 2, i32 6, ptr %b0v68, i32 6, ptr %b0v67)
  %b0v70 = call ptr @vq_f11(ptr %b0v1, ptr %b0v67, ptr %b0v69, ptr %b0v65)
  %b0v71 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p4, i32 2, i32 6, ptr %b0v70, i32 6, ptr %b0v1)
  %b0v72 = xor i32 %b0v71, 1
  %b0v73 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_73)
  %b0v74 = call ptr @vq_f5(i32 %b0v72, ptr %b0v73)
  %b0v75 = call ptr @vastitas_int_add_v1(ptr %b0v61, ptr %b0v74)
  %b0v76 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_76)
  %b0v77 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v76)
  %b0v78 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_78)
  %b0v79 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 2, i32 6, ptr %b0v77, i32 0, ptr %b0v78)
  %b0v80 = call ptr @vq_f0(ptr %b0v5, ptr %b0v79)
  %b0v81 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p4, i32 2, i32 6, ptr %b0v80, i32 6, ptr %b0v1)
  %b0v82 = xor i32 %b0v81, 1
  %b0v83 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_83)
  %b0v84 = call ptr @vq_f5(i32 %b0v82, ptr %b0v83)
  %b0v85 = call ptr @vastitas_int_add_v1(ptr %b0v75, ptr %b0v84)
  %b0v86 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v24, i32 6, ptr %b0v28)
  %b0v87 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_87)
  %b0v88 = call i32 @vq_f6(ptr %b0v86, ptr %b0v1, ptr %b0v87)
  %b0v89 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_89)
  %b0v90 = call ptr @vq_f5(i32 %b0v88, ptr %b0v89)
  %b0v91 = call ptr @vastitas_int_add_v1(ptr %b0v85, ptr %b0v90)
  %b0v92 = or i32 0, 1
  %b0v93 = call ptr @vq_f2(i32 %b0v92, ptr %b0v1, ptr %b0v28)
  %b0v94 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_94)
  %b0v95 = call i32 @vq_f6(ptr %b0v93, ptr %b0v1, ptr %b0v94)
  %b0v96 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_96)
  %b0v97 = call ptr @vq_f5(i32 %b0v95, ptr %b0v96)
  %b0v98 = call ptr @vastitas_int_add_v1(ptr %b0v91, ptr %b0v97)
  %b0v99 = or i32 0, 0
  %b0v100 = call ptr @vq_f2(i32 %b0v99, ptr %b0v1, ptr %b0v28)
  %b0v101 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_101)
  %b0v102 = call i32 @vq_f6(ptr %b0v100, ptr %b0v1, ptr %b0v101)
  %b0v103 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_103)
  %b0v104 = call ptr @vq_f5(i32 %b0v102, ptr %b0v103)
  %b0v105 = call ptr @vastitas_int_add_v1(ptr %b0v98, ptr %b0v104)
  %b0v106 = or i32 0, 1
  %b0v107 = call ptr @vq_f4(i32 %b0v106, ptr %b0v1, ptr %b0v28)
  %b0v108 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_108)
  %b0v109 = call i32 @vq_f6(ptr %b0v107, ptr %b0v1, ptr %b0v108)
  %b0v110 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_110)
  %b0v111 = call ptr @vq_f5(i32 %b0v109, ptr %b0v110)
  %b0v112 = call ptr @vastitas_int_add_v1(ptr %b0v105, ptr %b0v111)
  %b0v113 = or i32 0, 0
  %b0v114 = call ptr @vq_f4(i32 %b0v113, ptr %b0v1, ptr %b0v28)
  %b0v115 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_115)
  %b0v116 = call i32 @vq_f6(ptr %b0v114, ptr %b0v1, ptr %b0v115)
  %b0v117 = call ptr @vastitas_int_decimal_v1(ptr @c7_0_117)
  %b0v118 = call ptr @vq_f5(i32 %b0v116, ptr %b0v117)
  %b0v119 = call ptr @vastitas_int_add_v1(ptr %b0v112, ptr %b0v118)
  br label %e0_1
e0_1:
  call void @vastitas_retain_v1(ptr %b0v119)
  call void @vastitas_release_v1(ptr %b0v118)
  call void @vastitas_release_v1(ptr %b0v117)
  call void @vastitas_release_v1(ptr %b0v115)
  call void @vastitas_release_v1(ptr %b0v114)
  call void @vastitas_release_v1(ptr %b0v112)
  call void @vastitas_release_v1(ptr %b0v111)
  call void @vastitas_release_v1(ptr %b0v110)
  call void @vastitas_release_v1(ptr %b0v108)
  call void @vastitas_release_v1(ptr %b0v107)
  call void @vastitas_release_v1(ptr %b0v105)
  call void @vastitas_release_v1(ptr %b0v104)
  call void @vastitas_release_v1(ptr %b0v103)
  call void @vastitas_release_v1(ptr %b0v101)
  call void @vastitas_release_v1(ptr %b0v100)
  call void @vastitas_release_v1(ptr %b0v98)
  call void @vastitas_release_v1(ptr %b0v97)
  call void @vastitas_release_v1(ptr %b0v96)
  call void @vastitas_release_v1(ptr %b0v94)
  call void @vastitas_release_v1(ptr %b0v93)
  call void @vastitas_release_v1(ptr %b0v91)
  call void @vastitas_release_v1(ptr %b0v90)
  call void @vastitas_release_v1(ptr %b0v89)
  call void @vastitas_release_v1(ptr %b0v87)
  call void @vastitas_release_v1(ptr %b0v86)
  call void @vastitas_release_v1(ptr %b0v85)
  call void @vastitas_release_v1(ptr %b0v84)
  call void @vastitas_release_v1(ptr %b0v83)
  call void @vastitas_release_v1(ptr %b0v80)
  call void @vastitas_release_v1(ptr %b0v79)
  call void @vastitas_release_v1(ptr %b0v78)
  call void @vastitas_release_v1(ptr %b0v77)
  call void @vastitas_release_v1(ptr %b0v76)
  call void @vastitas_release_v1(ptr %b0v75)
  call void @vastitas_release_v1(ptr %b0v74)
  call void @vastitas_release_v1(ptr %b0v73)
  call void @vastitas_release_v1(ptr %b0v70)
  call void @vastitas_release_v1(ptr %b0v69)
  call void @vastitas_release_v1(ptr %b0v68)
  call void @vastitas_release_v1(ptr %b0v67)
  call void @vastitas_release_v1(ptr %b0v66)
  call void @vastitas_release_v1(ptr %b0v65)
  call void @vastitas_release_v1(ptr %b0v64)
  call void @vastitas_release_v1(ptr %b0v63)
  call void @vastitas_release_v1(ptr %b0v62)
  call void @vastitas_release_v1(ptr %b0v61)
  call void @vastitas_release_v1(ptr %b0v60)
  call void @vastitas_release_v1(ptr %b0v59)
  call void @vastitas_release_v1(ptr %b0v57)
  call void @vastitas_release_v1(ptr %b0v56)
  call void @vastitas_release_v1(ptr %b0v55)
  call void @vastitas_release_v1(ptr %b0v54)
  call void @vastitas_release_v1(ptr %b0v52)
  call void @vastitas_release_v1(ptr %b0v51)
  call void @vastitas_release_v1(ptr %b0v50)
  call void @vastitas_release_v1(ptr %b0v49)
  call void @vastitas_release_v1(ptr %b0v48)
  call void @vastitas_release_v1(ptr %b0v47)
  call void @vastitas_release_v1(ptr %b0v46)
  call void @vastitas_release_v1(ptr %b0v45)
  call void @vastitas_release_v1(ptr %b0v44)
  call void @vastitas_release_v1(ptr %b0v42)
  call void @vastitas_release_v1(ptr %b0v41)
  call void @vastitas_release_v1(ptr %b0v40)
  call void @vastitas_release_v1(ptr %b0v39)
  call void @vastitas_release_v1(ptr %b0v38)
  call void @vastitas_release_v1(ptr %b0v37)
  call void @vastitas_release_v1(ptr %b0v36)
  call void @vastitas_release_v1(ptr %b0v35)
  call void @vastitas_release_v1(ptr %b0v33)
  call void @vastitas_release_v1(ptr %b0v32)
  call void @vastitas_release_v1(ptr %b0v31)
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
  call void @vastitas_release_v1(ptr %b0v19)
  call void @vastitas_release_v1(ptr %b0v18)
  call void @vastitas_release_v1(ptr %b0v17)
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
  br label %b1
; block (Int, Int)
b1:
  %b1v0 = phi ptr [ %b0v119, %e0_1 ]
  %b1v1 = phi ptr [ %b0v119, %e0_1 ]
  call void @vastitas_print_v1(ptr @show1, i64 8, i32 0, ptr %b1v0, i32 0)
  %b1v2 = call ptr @vastitas_int_decimal_v1(ptr @c7_1_2)
  %b1v3 = call i32 @vastitas_int_eq_v1(ptr %b1v1, ptr %b1v2)
  %cond1 = icmp ne i32 %b1v3, 0
  br i1 %cond1, label %e1_2, label %e1_3
e1_2:
  call void @vastitas_release_v1(ptr %b1v2)
  call void @vastitas_release_v1(ptr %b1v1)
  call void @vastitas_release_v1(ptr %b1v0)
  br label %b2
e1_3:
  call void @vastitas_release_v1(ptr %b1v2)
  call void @vastitas_release_v1(ptr %b1v1)
  call void @vastitas_release_v1(ptr %b1v0)
  br label %b3
; block ()
b2:
  %b2v0 = call ptr @vastitas_int_decimal_v1(ptr @c7_2_0)
  br label %e2_4
e2_4:
  br label %b4
; block ()
b3:
  %b3v0 = call ptr @vastitas_int_decimal_v1(ptr @c7_3_0)
  br label %e3_4
e3_4:
  br label %b4
; block (Int)
b4:
  %b4v0 = phi ptr [ %b2v0, %e2_4 ], [ %b3v0, %e3_4 ]
  ret ptr %b4v0
}
; flow -> Indexed
define internal ptr @vq_f8(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f9(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f10(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p18, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f11(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f7()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  %final = call i32 @vastitas_output_finish_v1(i32 %status)
  ret i32 %final
}
