target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare void @vastitas_initialize_primitives_v1()
declare i32 @vastitas_exit_status_v1(ptr)
declare void @vastitas_retain_v1(ptr)
declare void @vastitas_release_v1(ptr)
declare ptr @vastitas_int_decimal_v1(ptr)
declare ptr @vastitas_int_add_v1(ptr, ptr)
declare ptr @vastitas_int_pair_first_v1(ptr)
declare i32 @vastitas_int_eq_v1(ptr, ptr)
@p0 = private constant [28 x i8] c"7 1 1 1 1 2 1 1 1 1 1 1 1 1\00"
@p1 = private constant [20 x i8] c"7 1 1 1 1 2 1 1 1 0\00"
@p2 = private constant [10 x i8] c"7 0 0 1 0\00"
@p3 = private constant [18 x i8] c"7 1 0 1 1 1 2 1 1\00"
@p4 = private constant [26 x i8] c"7 1 0 1 2 1 1 1 1 1 0 1 1\00"
@p5 = private constant [30 x i8] c"7 1 1 1 1 2 1 1 2 0 1 1 1 1 1\00"
@p6 = private constant [43 x i8] c"7 2 1 2 2 0 2 1 1 2 1 0 -1 1 1 1 2 1 0 1 1\00"
@p7 = private constant [20 x i8] c"7 1 1 1 1 2 1 1 1 0\00"
@p8 = private constant [18 x i8] c"7 1 1 1 1 2 1 1 0\00"
@p9 = private constant [46 x i8] c"7 2 2 1 2 0 2 1 1 1 2 1 0 1 1 2 0 1 2 0 1 1 1\00"
@p10 = private constant [3 x i8] c"11\00"
@p11 = private constant [9 x i8] c"13 1 1 1\00"
@p12 = private constant [55 x i8] c"7 2 1 2 2 2 1 1 1 2 0 0 -1 1 2 1 2 2 0 1 1 1 2 0 1 1 1\00"
@p13 = private constant [11 x i8] c"13 1 2 0 1\00"
@p14 = private constant [55 x i8] c"7 2 1 2 2 1 1 1 1 2 0 0 -1 1 2 1 2 0 1 1 1 1 2 1 0 1 1\00"
@p15 = private constant [55 x i8] c"7 2 1 2 2 1 1 1 1 2 0 0 -1 1 2 1 2 0 1 1 1 1 2 1 0 1 1\00"
@p16 = private constant [9 x i8] c"13 0 1 1\00"
@p17 = private constant [9 x i8] c"13 0 1 1\00"
@p18 = private constant [3 x i8] c"12\00"
@p19 = private constant [7 x i8] c"13 0 0\00"
@p20 = private constant [55 x i8] c"7 2 1 2 2 0 2 1 1 2 1 0 -1 1 2 1 2 1 0 1 1 1 2 0 1 1 1\00"
@p21 = private constant [2 x i8] c"9\00"
@p22 = private constant [2 x i8] c"8\00"
@p23 = private constant [3 x i8] c"10\00"
declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)
declare i32 @vastitas_primitive_bool_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_pair_v1(ptr, i32, ...)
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
; flow -> Int
@c1_0_0 = private constant [3 x i8] c"42\00"
@c1_0_5 = private constant [2 x i8] c"1\00"
@c1_0_15 = private constant [2 x i8] c"2\00"
@c1_0_21 = private constant [2 x i8] c"1\00"
@c1_0_23 = private constant [2 x i8] c"3\00"
@c1_0_31 = private constant [2 x i8] c"2\00"
@c1_0_33 = private constant [2 x i8] c"4\00"
@c1_0_41 = private constant [2 x i8] c"0\00"
@c1_0_43 = private constant [2 x i8] c"5\00"
@c1_0_51 = private constant [2 x i8] c"6\00"
@c1_0_55 = private constant [2 x i8] c"3\00"
@c1_0_60 = private constant [2 x i8] c"9\00"
@c1_0_62 = private constant [2 x i8] c"7\00"
@c1_0_72 = private constant [2 x i8] c"8\00"
@c1_0_80 = private constant [2 x i8] c"1\00"
@c1_0_82 = private constant [2 x i8] c"9\00"
@c1_0_88 = private constant [2 x i8] c"1\00"
@c1_0_90 = private constant [3 x i8] c"10\00"
@c1_0_100 = private constant [3 x i8] c"11\00"
@c1_0_110 = private constant [3 x i8] c"12\00"
define internal ptr @vq_f1() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_0)
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 0)
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 0)
  %b0v3 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p23, i32 2, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  %b0v4 = xor i32 %b0v3, 1
  %b0v5 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_5)
  %b0v6 = call ptr @vq_f0(i32 %b0v4, ptr %b0v5)
  %b0v7 = call ptr @vastitas_int_add_v1(ptr %b0v0, ptr %b0v6)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 0)
  %b0v9 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 0)
  %b0v10 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v8, i32 6, ptr %b0v9)
  %b0v11 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 0)
  %b0v12 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 0)
  %b0v13 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v11, i32 6, ptr %b0v12)
  %b0v14 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p23, i32 2, i32 6, ptr %b0v10, i32 6, ptr %b0v13)
  %b0v15 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_15)
  %b0v16 = call ptr @vq_f0(i32 %b0v14, ptr %b0v15)
  %b0v17 = call ptr @vastitas_int_add_v1(ptr %b0v7, ptr %b0v16)
  %b0v18 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 0)
  %b0v19 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p16, i32 1, i32 6, ptr %b0v18)
  %b0v20 = call ptr @vastitas_int_pair_first_v1(ptr %b0v19)
  %b0v21 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_21)
  %b0v22 = call i32 @vastitas_int_eq_v1(ptr %b0v20, ptr %b0v21)
  %b0v23 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_23)
  %b0v24 = call ptr @vq_f0(i32 %b0v22, ptr %b0v23)
  %b0v25 = call ptr @vastitas_int_add_v1(ptr %b0v17, ptr %b0v24)
  %b0v26 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 0)
  %b0v27 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 0)
  %b0v28 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v26, i32 6, ptr %b0v27)
  %b0v29 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p17, i32 1, i32 6, ptr %b0v28)
  %b0v30 = call ptr @vastitas_int_pair_first_v1(ptr %b0v29)
  %b0v31 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_31)
  %b0v32 = call i32 @vastitas_int_eq_v1(ptr %b0v30, ptr %b0v31)
  %b0v33 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_33)
  %b0v34 = call ptr @vq_f0(i32 %b0v32, ptr %b0v33)
  %b0v35 = call ptr @vastitas_int_add_v1(ptr %b0v25, ptr %b0v34)
  %b0v36 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 0)
  %b0v37 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 0)
  %b0v38 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v36, i32 6, ptr %b0v37)
  %b0v39 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p17, i32 1, i32 6, ptr %b0v38)
  %b0v40 = call ptr @vastitas_int_pair_first_v1(ptr %b0v39)
  %b0v41 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_41)
  %b0v42 = call i32 @vastitas_int_eq_v1(ptr %b0v40, ptr %b0v41)
  %b0v43 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_43)
  %b0v44 = call ptr @vq_f0(i32 %b0v42, ptr %b0v43)
  %b0v45 = call ptr @vastitas_int_add_v1(ptr %b0v35, ptr %b0v44)
  %b0v46 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v47 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v48 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v46, i32 6, ptr %b0v47)
  %b0v49 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v50 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p23, i32 2, i32 6, ptr %b0v48, i32 6, ptr %b0v49)
  %b0v51 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_51)
  %b0v52 = call ptr @vq_f0(i32 %b0v50, ptr %b0v51)
  %b0v53 = call ptr @vastitas_int_add_v1(ptr %b0v45, ptr %b0v52)
  %b0v54 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 0)
  %b0v55 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_55)
  %b0v56 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p18, i32 1, i32 0, ptr %b0v55)
  %b0v57 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v54, i32 6, ptr %b0v56)
  %b0v58 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p19, i32 1, i32 6, ptr %b0v57)
  %b0v59 = call ptr @vastitas_int_pair_first_v1(ptr %b0v58)
  %b0v60 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_60)
  %b0v61 = call i32 @vastitas_int_eq_v1(ptr %b0v59, ptr %b0v60)
  %b0v62 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_62)
  %b0v63 = call ptr @vq_f0(i32 %b0v61, ptr %b0v62)
  %b0v64 = call ptr @vastitas_int_add_v1(ptr %b0v53, ptr %b0v63)
  %b0v65 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v66 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v67 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v68 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 2, i32 6, ptr %b0v66, i32 6, ptr %b0v67)
  %b0v69 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v65, i32 6, ptr %b0v68)
  %b0v70 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v71 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p23, i32 2, i32 6, ptr %b0v69, i32 6, ptr %b0v70)
  %b0v72 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_72)
  %b0v73 = call ptr @vq_f0(i32 %b0v71, ptr %b0v72)
  %b0v74 = call ptr @vastitas_int_add_v1(ptr %b0v64, ptr %b0v73)
  %b0v75 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v76 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v77 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 2, i32 6, ptr %b0v75, i32 6, ptr %b0v76)
  %b0v78 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p11, i32 1, i32 6, ptr %b0v77)
  %b0v79 = call ptr @vastitas_int_pair_first_v1(ptr %b0v78)
  %b0v80 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_80)
  %b0v81 = call i32 @vastitas_int_eq_v1(ptr %b0v79, ptr %b0v80)
  %b0v82 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_82)
  %b0v83 = call ptr @vq_f0(i32 %b0v81, ptr %b0v82)
  %b0v84 = call ptr @vastitas_int_add_v1(ptr %b0v74, ptr %b0v83)
  %b0v85 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v86 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p13, i32 1, i32 6, ptr %b0v85)
  %b0v87 = call ptr @vastitas_int_pair_first_v1(ptr %b0v86)
  %b0v88 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_88)
  %b0v89 = call i32 @vastitas_int_eq_v1(ptr %b0v87, ptr %b0v88)
  %b0v90 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_90)
  %b0v91 = call ptr @vq_f0(i32 %b0v89, ptr %b0v90)
  %b0v92 = call ptr @vastitas_int_add_v1(ptr %b0v84, ptr %b0v91)
  %b0v93 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 0)
  %b0v94 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 0)
  %b0v95 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v93, i32 6, ptr %b0v94)
  %b0v96 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 0)
  %b0v97 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 0)
  %b0v98 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v96, i32 6, ptr %b0v97)
  %b0v99 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p23, i32 2, i32 6, ptr %b0v95, i32 6, ptr %b0v98)
  %b0v100 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_100)
  %b0v101 = call ptr @vq_f0(i32 %b0v99, ptr %b0v100)
  %b0v102 = call ptr @vastitas_int_add_v1(ptr %b0v92, ptr %b0v101)
  %b0v103 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v104 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 1, i32 6, ptr %b0v103)
  %b0v105 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p20, i32 0)
  %b0v106 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v107 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 1, i32 6, ptr %b0v106)
  %b0v108 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v105, i32 6, ptr %b0v107)
  %b0v109 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p23, i32 2, i32 6, ptr %b0v104, i32 6, ptr %b0v108)
  %b0v110 = call ptr @vastitas_int_decimal_v1(ptr @c1_0_110)
  %b0v111 = call ptr @vq_f0(i32 %b0v109, ptr %b0v110)
  %b0v112 = call ptr @vastitas_int_add_v1(ptr %b0v102, ptr %b0v111)
  call void @vastitas_release_v1(ptr %b0v111)
  call void @vastitas_release_v1(ptr %b0v110)
  call void @vastitas_release_v1(ptr %b0v108)
  call void @vastitas_release_v1(ptr %b0v107)
  call void @vastitas_release_v1(ptr %b0v106)
  call void @vastitas_release_v1(ptr %b0v105)
  call void @vastitas_release_v1(ptr %b0v104)
  call void @vastitas_release_v1(ptr %b0v103)
  call void @vastitas_release_v1(ptr %b0v102)
  call void @vastitas_release_v1(ptr %b0v101)
  call void @vastitas_release_v1(ptr %b0v100)
  call void @vastitas_release_v1(ptr %b0v98)
  call void @vastitas_release_v1(ptr %b0v97)
  call void @vastitas_release_v1(ptr %b0v96)
  call void @vastitas_release_v1(ptr %b0v95)
  call void @vastitas_release_v1(ptr %b0v94)
  call void @vastitas_release_v1(ptr %b0v93)
  call void @vastitas_release_v1(ptr %b0v92)
  call void @vastitas_release_v1(ptr %b0v91)
  call void @vastitas_release_v1(ptr %b0v90)
  call void @vastitas_release_v1(ptr %b0v88)
  call void @vastitas_release_v1(ptr %b0v87)
  call void @vastitas_release_v1(ptr %b0v86)
  call void @vastitas_release_v1(ptr %b0v85)
  call void @vastitas_release_v1(ptr %b0v84)
  call void @vastitas_release_v1(ptr %b0v83)
  call void @vastitas_release_v1(ptr %b0v82)
  call void @vastitas_release_v1(ptr %b0v80)
  call void @vastitas_release_v1(ptr %b0v79)
  call void @vastitas_release_v1(ptr %b0v78)
  call void @vastitas_release_v1(ptr %b0v77)
  call void @vastitas_release_v1(ptr %b0v76)
  call void @vastitas_release_v1(ptr %b0v75)
  call void @vastitas_release_v1(ptr %b0v74)
  call void @vastitas_release_v1(ptr %b0v73)
  call void @vastitas_release_v1(ptr %b0v72)
  call void @vastitas_release_v1(ptr %b0v70)
  call void @vastitas_release_v1(ptr %b0v69)
  call void @vastitas_release_v1(ptr %b0v68)
  call void @vastitas_release_v1(ptr %b0v67)
  call void @vastitas_release_v1(ptr %b0v66)
  call void @vastitas_release_v1(ptr %b0v65)
  call void @vastitas_release_v1(ptr %b0v64)
  call void @vastitas_release_v1(ptr %b0v63)
  call void @vastitas_release_v1(ptr %b0v62)
  call void @vastitas_release_v1(ptr %b0v60)
  call void @vastitas_release_v1(ptr %b0v59)
  call void @vastitas_release_v1(ptr %b0v58)
  call void @vastitas_release_v1(ptr %b0v57)
  call void @vastitas_release_v1(ptr %b0v56)
  call void @vastitas_release_v1(ptr %b0v55)
  call void @vastitas_release_v1(ptr %b0v54)
  call void @vastitas_release_v1(ptr %b0v53)
  call void @vastitas_release_v1(ptr %b0v52)
  call void @vastitas_release_v1(ptr %b0v51)
  call void @vastitas_release_v1(ptr %b0v49)
  call void @vastitas_release_v1(ptr %b0v48)
  call void @vastitas_release_v1(ptr %b0v47)
  call void @vastitas_release_v1(ptr %b0v46)
  call void @vastitas_release_v1(ptr %b0v45)
  call void @vastitas_release_v1(ptr %b0v44)
  call void @vastitas_release_v1(ptr %b0v43)
  call void @vastitas_release_v1(ptr %b0v41)
  call void @vastitas_release_v1(ptr %b0v40)
  call void @vastitas_release_v1(ptr %b0v39)
  call void @vastitas_release_v1(ptr %b0v38)
  call void @vastitas_release_v1(ptr %b0v37)
  call void @vastitas_release_v1(ptr %b0v36)
  call void @vastitas_release_v1(ptr %b0v35)
  call void @vastitas_release_v1(ptr %b0v34)
  call void @vastitas_release_v1(ptr %b0v33)
  call void @vastitas_release_v1(ptr %b0v31)
  call void @vastitas_release_v1(ptr %b0v30)
  call void @vastitas_release_v1(ptr %b0v29)
  call void @vastitas_release_v1(ptr %b0v28)
  call void @vastitas_release_v1(ptr %b0v27)
  call void @vastitas_release_v1(ptr %b0v26)
  call void @vastitas_release_v1(ptr %b0v25)
  call void @vastitas_release_v1(ptr %b0v24)
  call void @vastitas_release_v1(ptr %b0v23)
  call void @vastitas_release_v1(ptr %b0v21)
  call void @vastitas_release_v1(ptr %b0v20)
  call void @vastitas_release_v1(ptr %b0v19)
  call void @vastitas_release_v1(ptr %b0v18)
  call void @vastitas_release_v1(ptr %b0v17)
  call void @vastitas_release_v1(ptr %b0v16)
  call void @vastitas_release_v1(ptr %b0v15)
  call void @vastitas_release_v1(ptr %b0v13)
  call void @vastitas_release_v1(ptr %b0v12)
  call void @vastitas_release_v1(ptr %b0v11)
  call void @vastitas_release_v1(ptr %b0v10)
  call void @vastitas_release_v1(ptr %b0v9)
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v0)
  ret ptr %b0v112
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f1()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  ret i32 %status
}
