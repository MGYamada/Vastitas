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
@p2 = private constant [3 x i8] c"21\00"
@p3 = private constant [3 x i8] c"20\00"
@p4 = private constant [5 x i8] c"24 0\00"
@p5 = private constant [19 x i8] c"14 1 0 1 1 1 2 1 1\00"
@p6 = private constant [19 x i8] c"14 1 0 1 1 1 1 6 1\00"
@p7 = private constant [27 x i8] c"14 1 0 1 2 1 1 1 1 1 0 5 1\00"
@p8 = private constant [3 x i8] c"19\00"
@p9 = private constant [3 x i8] c"25\00"
@p10 = private constant [3 x i8] c"25\00"
@p11 = private constant [3 x i8] c"19\00"
@p12 = private constant [3 x i8] c"25\00"
@p13 = private constant [3 x i8] c"25\00"
@p14 = private constant [3 x i8] c"19\00"
@p15 = private constant [3 x i8] c"25\00"
@p16 = private constant [3 x i8] c"19\00"
@p17 = private constant [3 x i8] c"25\00"
@p18 = private constant [3 x i8] c"25\00"
@p19 = private constant [3 x i8] c"19\00"
@p20 = private constant [3 x i8] c"25\00"
@p21 = private constant [19 x i8] c"48 1 1 1 1 1 0 1 1\00"
@p22 = private constant [3 x i8] c"25\00"
@p23 = private constant [3 x i8] c"19\00"
@p24 = private constant [19 x i8] c"48 1 1 1 1 1 1 2 1\00"
@p25 = private constant [3 x i8] c"26\00"
@p26 = private constant [3 x i8] c"19\00"
@p27 = private constant [19 x i8] c"48 1 1 1 1 1 1 2 1\00"
@p28 = private constant [3 x i8] c"19\00"
@p29 = private constant [3 x i8] c"25\00"
declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)
declare i32 @vastitas_primitive_bool_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_pair_v1(ptr, i32, ...)
; flow -> Indexed
define internal ptr @vq_f0(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 2, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v4)
  %b0v6 = call ptr @vq_f11(ptr %b0v1, ptr %b0v0, ptr %b0v2, ptr %b0v4, ptr %b0v5, ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v6
}
; flow -> Indexed
define internal ptr @vq_f1(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v3)
  %b0v5 = call ptr @vq_f12(ptr %b0v0, ptr %b0v0, ptr %b0v1, ptr %b0v3, ptr %b0v4, ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f2(i32 %b0v0) {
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
  %b1v0 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  br label %e1_3
e1_3:
  br label %b3
; block ()
b2:
  %b2v0 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  br label %e2_3
e2_3:
  br label %b3
; block (Indexed)
b3:
  %b3v0 = phi ptr [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]
  ret ptr %b3v0
}
; flow -> Indexed
define internal ptr @vq_f3(i32 %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Bool, Indexed, Indexed)
b0:
  %b0v3 = call ptr @vq_f2(i32 %b0v0)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v1)
  %b0v5 = call ptr @vq_f13(ptr %b0v3, ptr %b0v1, ptr %b0v4, ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f4(i32 %b0v0, ptr %b0v1, ptr %b0v2) {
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
; block (Bool, Indexed, Indexed)
b1:
  %b1v0 = phi i32 [ %b0v0, %e0_1 ]
  %b1v1 = phi ptr [ %b0v1, %e0_1 ]
  %b1v2 = phi ptr [ %b0v2, %e0_1 ]
  %b1v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  br label %e1_3
e1_3:
  br label %b3
; block (Bool, Indexed, Indexed)
b2:
  %b2v0 = phi i32 [ %b0v0, %e0_2 ]
  %b2v1 = phi ptr [ %b0v1, %e0_2 ]
  %b2v2 = phi ptr [ %b0v2, %e0_2 ]
  %b2v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  br label %e2_3
e2_3:
  br label %b3
; block (Indexed, Bool, Indexed, Indexed)
b3:
  %b3v0 = phi ptr [ %b1v3, %e1_3 ], [ %b2v3, %e2_3 ]
  %b3v1 = phi i32 [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]
  %b3v2 = phi ptr [ %b1v1, %e1_3 ], [ %b2v1, %e2_3 ]
  %b3v3 = phi ptr [ %b1v2, %e1_3 ], [ %b2v2, %e2_3 ]
  %cond3 = icmp ne i32 %b3v1, 0
  br i1 %cond3, label %e3_4, label %e3_5
e3_4:
  br label %b4
e3_5:
  br label %b5
; block (Indexed, Indexed, Indexed)
b4:
  %b4v0 = phi ptr [ %b3v0, %e3_4 ]
  %b4v1 = phi ptr [ %b3v2, %e3_4 ]
  %b4v2 = phi ptr [ %b3v3, %e3_4 ]
  %b4v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  br label %e4_6
e4_6:
  br label %b6
; block (Indexed, Indexed, Indexed)
b5:
  %b5v0 = phi ptr [ %b3v0, %e3_5 ]
  %b5v1 = phi ptr [ %b3v2, %e3_5 ]
  %b5v2 = phi ptr [ %b3v3, %e3_5 ]
  %b5v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  br label %e5_6
e5_6:
  br label %b6
; block (Indexed, Indexed, Indexed, Indexed)
b6:
  %b6v0 = phi ptr [ %b4v3, %e4_6 ], [ %b5v3, %e5_6 ]
  %b6v1 = phi ptr [ %b4v0, %e4_6 ], [ %b5v0, %e5_6 ]
  %b6v2 = phi ptr [ %b4v1, %e4_6 ], [ %b5v1, %e5_6 ]
  %b6v3 = phi ptr [ %b4v2, %e4_6 ], [ %b5v2, %e5_6 ]
  %b6v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 2, i32 6, ptr %b6v1, i32 6, ptr %b6v2)
  %b6v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 2, i32 6, ptr %b6v1, i32 6, ptr %b6v4)
  %b6v6 = call ptr @vq_f14(ptr %b6v1, ptr %b6v1, ptr %b6v2, ptr %b6v4, ptr %b6v5, ptr %b6v3)
  call void @vastitas_release_v1(ptr %b6v5)
  call void @vastitas_release_v1(ptr %b6v4)
  call void @vastitas_release_v1(ptr %b6v3)
  call void @vastitas_release_v1(ptr %b6v2)
  call void @vastitas_release_v1(ptr %b6v1)
  call void @vastitas_release_v1(ptr %b6v0)
  ret ptr %b6v6
}
; flow -> Indexed
define internal ptr @vq_f5(i32 %b0v0, i32 %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Bool, Bool, Indexed, Indexed)
b0:
  %cond0 = icmp ne i32 %b0v0, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  call void @vastitas_retain_v1(ptr %b0v2)
  call void @vastitas_retain_v1(ptr %b0v3)
  br label %b1
e0_2:
  call void @vastitas_retain_v1(ptr %b0v2)
  call void @vastitas_retain_v1(ptr %b0v3)
  br label %b2
; block (Bool, Indexed, Indexed)
b1:
  %b1v0 = phi i32 [ %b0v1, %e0_1 ]
  %b1v1 = phi ptr [ %b0v2, %e0_1 ]
  %b1v2 = phi ptr [ %b0v3, %e0_1 ]
  %b1v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  br label %e1_3
e1_3:
  br label %b3
; block (Bool, Indexed, Indexed)
b2:
  %b2v0 = phi i32 [ %b0v1, %e0_2 ]
  %b2v1 = phi ptr [ %b0v2, %e0_2 ]
  %b2v2 = phi ptr [ %b0v3, %e0_2 ]
  %b2v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  br label %e2_3
e2_3:
  br label %b3
; block (Indexed, Bool, Indexed, Indexed)
b3:
  %b3v0 = phi ptr [ %b1v3, %e1_3 ], [ %b2v3, %e2_3 ]
  %b3v1 = phi i32 [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]
  %b3v2 = phi ptr [ %b1v1, %e1_3 ], [ %b2v1, %e2_3 ]
  %b3v3 = phi ptr [ %b1v2, %e1_3 ], [ %b2v2, %e2_3 ]
  %b3v4 = call ptr @vq_f2(i32 %b3v1)
  %b3v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 2, i32 6, ptr %b3v4, i32 6, ptr %b3v2)
  %b3v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b3v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 2, i32 6, ptr %b3v6, i32 6, ptr %b3v5)
  %b3v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 2, i32 6, ptr %b3v0, i32 6, ptr %b3v7)
  %b3v9 = call ptr @vq_f15(ptr %b3v4, ptr %b3v0, ptr %b3v2, ptr %b3v5, ptr %b3v7, ptr %b3v8, ptr %b3v3)
  call void @vastitas_release_v1(ptr %b3v8)
  call void @vastitas_release_v1(ptr %b3v7)
  call void @vastitas_release_v1(ptr %b3v6)
  call void @vastitas_release_v1(ptr %b3v5)
  call void @vastitas_release_v1(ptr %b3v4)
  call void @vastitas_release_v1(ptr %b3v3)
  call void @vastitas_release_v1(ptr %b3v2)
  call void @vastitas_release_v1(ptr %b3v0)
  ret ptr %b3v9
}
; flow -> Indexed
define internal ptr @vq_f6(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p23, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v3)
  %b0v6 = call ptr @vq_f16(ptr %b0v3, ptr %b0v5, ptr %b0v2)
  %b0v7 = call ptr @vq_f17(ptr %b0v0, ptr %b0v1, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret ptr %b0v7
}
; flow -> Indexed
define internal ptr @vq_f7(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p26, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v3)
  %b0v6 = call ptr @vq_f18(ptr %b0v3, ptr %b0v5, ptr %b0v2)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p28, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v8 = call ptr @vq_f19(ptr %b0v0, ptr %b0v1, ptr %b0v7, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret ptr %b0v8
}
; flow -> Int
@c8_1_0 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f8(i32 %b0v0, ptr %b0v1) {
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
  %b1v0 = call ptr @vastitas_int_decimal_v1(ptr @c8_1_0)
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
@c9_0_10 = private constant [2 x i8] c"1\00"
define internal i32 @vq_f9(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Int)
b0:
  %b0v3 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p2, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p4, i32 1, i32 6, ptr %b0v0)
  %b0v5 = call ptr @vastitas_int_pair_first_v1(ptr %b0v4)
  %b0v6 = call i32 @vastitas_int_eq_v1(ptr %b0v5, ptr %b0v2)
  %b0v7 = and i32 %b0v3, %b0v6
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p4, i32 1, i32 6, ptr %b0v0)
  %b0v9 = call ptr @vastitas_int_pair_second_v1(ptr %b0v8)
  %b0v10 = call ptr @vastitas_int_decimal_v1(ptr @c9_0_10)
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
@c10_0_0 = private constant [2 x i8] c"3\00"
@c10_0_4 = private constant [3 x i8] c"64\00"
@c10_0_6 = private constant [2 x i8] c"1\00"
@c10_0_9 = private constant [3 x i8] c"16\00"
@c10_0_11 = private constant [2 x i8] c"1\00"
@c10_0_15 = private constant [3 x i8] c"14\00"
@c10_0_17 = private constant [2 x i8] c"1\00"
@c10_0_20 = private constant [2 x i8] c"6\00"
@c10_0_22 = private constant [2 x i8] c"2\00"
@c10_0_26 = private constant [3 x i8] c"81\00"
@c10_0_28 = private constant [2 x i8] c"1\00"
@c10_0_31 = private constant [4 x i8] c"108\00"
@c10_0_33 = private constant [2 x i8] c"4\00"
@c10_0_37 = private constant [4 x i8] c"108\00"
@c10_0_39 = private constant [2 x i8] c"1\00"
@c10_0_42 = private constant [3 x i8] c"36\00"
@c10_0_44 = private constant [2 x i8] c"8\00"
@c10_0_48 = private constant [2 x i8] c"9\00"
@c10_0_50 = private constant [2 x i8] c"2\00"
@c10_0_53 = private constant [3 x i8] c"12\00"
@c10_0_55 = private constant [3 x i8] c"16\00"
@c10_0_59 = private constant [3 x i8] c"18\00"
@c10_0_61 = private constant [2 x i8] c"1\00"
@c10_0_64 = private constant [2 x i8] c"6\00"
@c10_0_66 = private constant [3 x i8] c"32\00"
@c10_0_71 = private constant [4 x i8] c"529\00"
@c10_0_73 = private constant [2 x i8] c"1\00"
@c10_0_76 = private constant [4 x i8] c"276\00"
@c10_0_78 = private constant [3 x i8] c"64\00"
@c10_0_83 = private constant [3 x i8] c"84\00"
@c10_0_85 = private constant [2 x i8] c"1\00"
@c10_0_88 = private constant [3 x i8] c"36\00"
@c10_0_90 = private constant [4 x i8] c"128\00"
@c10_0_94 = private constant [3 x i8] c"64\00"
@c10_0_96 = private constant [2 x i8] c"1\00"
@c10_0_99 = private constant [3 x i8] c"16\00"
@c10_0_101 = private constant [4 x i8] c"256\00"
@c10_0_105 = private constant [3 x i8] c"64\00"
@c10_0_107 = private constant [2 x i8] c"1\00"
@c10_0_110 = private constant [3 x i8] c"16\00"
@c10_0_112 = private constant [4 x i8] c"512\00"
@c10_0_117 = private constant [3 x i8] c"63\00"
@c10_0_119 = private constant [2 x i8] c"1\00"
@c10_0_124 = private constant [5 x i8] c"1024\00"
@c10_0_128 = private constant [3 x i8] c"63\00"
@c10_0_130 = private constant [2 x i8] c"1\00"
@c10_0_135 = private constant [5 x i8] c"2048\00"
@c10_0_139 = private constant [3 x i8] c"63\00"
@c10_0_141 = private constant [2 x i8] c"1\00"
@c10_0_146 = private constant [5 x i8] c"4096\00"
@c10_0_150 = private constant [3 x i8] c"81\00"
@c10_0_152 = private constant [2 x i8] c"1\00"
@c10_0_155 = private constant [4 x i8] c"108\00"
@c10_0_157 = private constant [5 x i8] c"8192\00"
@c10_0_161 = private constant [4 x i8] c"108\00"
@c10_0_163 = private constant [2 x i8] c"1\00"
@c10_0_166 = private constant [3 x i8] c"36\00"
@c10_0_168 = private constant [6 x i8] c"16384\00"
@c10_1_2 = private constant [2 x i8] c"0\00"
@c10_2_0 = private constant [2 x i8] c"0\00"
@c10_3_0 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f10() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_0)
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v0)
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v4 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_4)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v4)
  %b0v6 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_6)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v5, i32 0, ptr %b0v6)
  %b0v8 = call ptr @vq_f0(ptr %b0v2, ptr %b0v3, ptr %b0v1, ptr %b0v7)
  %b0v9 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_9)
  %b0v10 = call i32 @vq_f9(ptr %b0v8, ptr %b0v1, ptr %b0v9)
  %b0v11 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_11)
  %b0v12 = call ptr @vq_f8(i32 %b0v10, ptr %b0v11)
  %b0v13 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v14 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v15 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_15)
  %b0v16 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v15)
  %b0v17 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_17)
  %b0v18 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v16, i32 0, ptr %b0v17)
  %b0v19 = call ptr @vq_f0(ptr %b0v13, ptr %b0v14, ptr %b0v1, ptr %b0v18)
  %b0v20 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_20)
  %b0v21 = call i32 @vq_f9(ptr %b0v19, ptr %b0v1, ptr %b0v20)
  %b0v22 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_22)
  %b0v23 = call ptr @vq_f8(i32 %b0v21, ptr %b0v22)
  %b0v24 = call ptr @vastitas_int_add_v1(ptr %b0v12, ptr %b0v23)
  %b0v25 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v26 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_26)
  %b0v27 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v26)
  %b0v28 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_28)
  %b0v29 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v27, i32 0, ptr %b0v28)
  %b0v30 = call ptr @vq_f1(ptr %b0v25, ptr %b0v1, ptr %b0v29)
  %b0v31 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_31)
  %b0v32 = call i32 @vq_f9(ptr %b0v30, ptr %b0v1, ptr %b0v31)
  %b0v33 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_33)
  %b0v34 = call ptr @vq_f8(i32 %b0v32, ptr %b0v33)
  %b0v35 = call ptr @vastitas_int_add_v1(ptr %b0v24, ptr %b0v34)
  %b0v36 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v37 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_37)
  %b0v38 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v37)
  %b0v39 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_39)
  %b0v40 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v38, i32 0, ptr %b0v39)
  %b0v41 = call ptr @vq_f1(ptr %b0v36, ptr %b0v1, ptr %b0v40)
  %b0v42 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_42)
  %b0v43 = call i32 @vq_f9(ptr %b0v41, ptr %b0v1, ptr %b0v42)
  %b0v44 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_44)
  %b0v45 = call ptr @vq_f8(i32 %b0v43, ptr %b0v44)
  %b0v46 = call ptr @vastitas_int_add_v1(ptr %b0v35, ptr %b0v45)
  %b0v47 = or i32 0, 1
  %b0v48 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_48)
  %b0v49 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v48)
  %b0v50 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_50)
  %b0v51 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v49, i32 0, ptr %b0v50)
  %b0v52 = call ptr @vq_f3(i32 %b0v47, ptr %b0v1, ptr %b0v51)
  %b0v53 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_53)
  %b0v54 = call i32 @vq_f9(ptr %b0v52, ptr %b0v1, ptr %b0v53)
  %b0v55 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_55)
  %b0v56 = call ptr @vq_f8(i32 %b0v54, ptr %b0v55)
  %b0v57 = call ptr @vastitas_int_add_v1(ptr %b0v46, ptr %b0v56)
  %b0v58 = or i32 0, 0
  %b0v59 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_59)
  %b0v60 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v59)
  %b0v61 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_61)
  %b0v62 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v60, i32 0, ptr %b0v61)
  %b0v63 = call ptr @vq_f3(i32 %b0v58, ptr %b0v1, ptr %b0v62)
  %b0v64 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_64)
  %b0v65 = call i32 @vq_f9(ptr %b0v63, ptr %b0v1, ptr %b0v64)
  %b0v66 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_66)
  %b0v67 = call ptr @vq_f8(i32 %b0v65, ptr %b0v66)
  %b0v68 = call ptr @vastitas_int_add_v1(ptr %b0v57, ptr %b0v67)
  %b0v69 = or i32 0, 1
  %b0v70 = or i32 0, 0
  %b0v71 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_71)
  %b0v72 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v71)
  %b0v73 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_73)
  %b0v74 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v72, i32 0, ptr %b0v73)
  %b0v75 = call ptr @vq_f5(i32 %b0v69, i32 %b0v70, ptr %b0v1, ptr %b0v74)
  %b0v76 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_76)
  %b0v77 = call i32 @vq_f9(ptr %b0v75, ptr %b0v1, ptr %b0v76)
  %b0v78 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_78)
  %b0v79 = call ptr @vq_f8(i32 %b0v77, ptr %b0v78)
  %b0v80 = call ptr @vastitas_int_add_v1(ptr %b0v68, ptr %b0v79)
  %b0v81 = or i32 0, 0
  %b0v82 = or i32 0, 1
  %b0v83 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_83)
  %b0v84 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v83)
  %b0v85 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_85)
  %b0v86 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v84, i32 0, ptr %b0v85)
  %b0v87 = call ptr @vq_f5(i32 %b0v81, i32 %b0v82, ptr %b0v1, ptr %b0v86)
  %b0v88 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_88)
  %b0v89 = call i32 @vq_f9(ptr %b0v87, ptr %b0v1, ptr %b0v88)
  %b0v90 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_90)
  %b0v91 = call ptr @vq_f8(i32 %b0v89, ptr %b0v90)
  %b0v92 = call ptr @vastitas_int_add_v1(ptr %b0v80, ptr %b0v91)
  %b0v93 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v94 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_94)
  %b0v95 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v94)
  %b0v96 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_96)
  %b0v97 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v95, i32 0, ptr %b0v96)
  %b0v98 = call ptr @vq_f6(ptr %b0v93, ptr %b0v1, ptr %b0v97)
  %b0v99 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_99)
  %b0v100 = call i32 @vq_f9(ptr %b0v98, ptr %b0v1, ptr %b0v99)
  %b0v101 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_101)
  %b0v102 = call ptr @vq_f8(i32 %b0v100, ptr %b0v101)
  %b0v103 = call ptr @vastitas_int_add_v1(ptr %b0v92, ptr %b0v102)
  %b0v104 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v105 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_105)
  %b0v106 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v105)
  %b0v107 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_107)
  %b0v108 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v106, i32 0, ptr %b0v107)
  %b0v109 = call ptr @vq_f7(ptr %b0v104, ptr %b0v1, ptr %b0v108)
  %b0v110 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_110)
  %b0v111 = call i32 @vq_f9(ptr %b0v109, ptr %b0v1, ptr %b0v110)
  %b0v112 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_112)
  %b0v113 = call ptr @vq_f8(i32 %b0v111, ptr %b0v112)
  %b0v114 = call ptr @vastitas_int_add_v1(ptr %b0v103, ptr %b0v113)
  %b0v115 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v116 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v117 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_117)
  %b0v118 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v117)
  %b0v119 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_119)
  %b0v120 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v118, i32 0, ptr %b0v119)
  %b0v121 = call ptr @vq_f0(ptr %b0v115, ptr %b0v116, ptr %b0v1, ptr %b0v120)
  %b0v122 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p2, i32 2, i32 6, ptr %b0v121, i32 6, ptr %b0v1)
  %b0v123 = xor i32 %b0v122, 1
  %b0v124 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_124)
  %b0v125 = call ptr @vq_f8(i32 %b0v123, ptr %b0v124)
  %b0v126 = call ptr @vastitas_int_add_v1(ptr %b0v114, ptr %b0v125)
  %b0v127 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v128 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_128)
  %b0v129 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v128)
  %b0v130 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_130)
  %b0v131 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v129, i32 0, ptr %b0v130)
  %b0v132 = call ptr @vq_f6(ptr %b0v127, ptr %b0v1, ptr %b0v131)
  %b0v133 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p2, i32 2, i32 6, ptr %b0v132, i32 6, ptr %b0v1)
  %b0v134 = xor i32 %b0v133, 1
  %b0v135 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_135)
  %b0v136 = call ptr @vq_f8(i32 %b0v134, ptr %b0v135)
  %b0v137 = call ptr @vastitas_int_add_v1(ptr %b0v126, ptr %b0v136)
  %b0v138 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v139 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_139)
  %b0v140 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v139)
  %b0v141 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_141)
  %b0v142 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v140, i32 0, ptr %b0v141)
  %b0v143 = call ptr @vq_f7(ptr %b0v138, ptr %b0v1, ptr %b0v142)
  %b0v144 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p2, i32 2, i32 6, ptr %b0v143, i32 6, ptr %b0v1)
  %b0v145 = xor i32 %b0v144, 1
  %b0v146 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_146)
  %b0v147 = call ptr @vq_f8(i32 %b0v145, ptr %b0v146)
  %b0v148 = call ptr @vastitas_int_add_v1(ptr %b0v137, ptr %b0v147)
  %b0v149 = or i32 0, 1
  %b0v150 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_150)
  %b0v151 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v150)
  %b0v152 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_152)
  %b0v153 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v151, i32 0, ptr %b0v152)
  %b0v154 = call ptr @vq_f4(i32 %b0v149, ptr %b0v1, ptr %b0v153)
  %b0v155 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_155)
  %b0v156 = call i32 @vq_f9(ptr %b0v154, ptr %b0v1, ptr %b0v155)
  %b0v157 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_157)
  %b0v158 = call ptr @vq_f8(i32 %b0v156, ptr %b0v157)
  %b0v159 = call ptr @vastitas_int_add_v1(ptr %b0v148, ptr %b0v158)
  %b0v160 = or i32 0, 0
  %b0v161 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_161)
  %b0v162 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 0, ptr %b0v161)
  %b0v163 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_163)
  %b0v164 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 2, i32 6, ptr %b0v162, i32 0, ptr %b0v163)
  %b0v165 = call ptr @vq_f4(i32 %b0v160, ptr %b0v1, ptr %b0v164)
  %b0v166 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_166)
  %b0v167 = call i32 @vq_f9(ptr %b0v165, ptr %b0v1, ptr %b0v166)
  %b0v168 = call ptr @vastitas_int_decimal_v1(ptr @c10_0_168)
  %b0v169 = call ptr @vq_f8(i32 %b0v167, ptr %b0v168)
  %b0v170 = call ptr @vastitas_int_add_v1(ptr %b0v159, ptr %b0v169)
  br label %e0_1
e0_1:
  call void @vastitas_retain_v1(ptr %b0v170)
  call void @vastitas_release_v1(ptr %b0v169)
  call void @vastitas_release_v1(ptr %b0v168)
  call void @vastitas_release_v1(ptr %b0v166)
  call void @vastitas_release_v1(ptr %b0v165)
  call void @vastitas_release_v1(ptr %b0v164)
  call void @vastitas_release_v1(ptr %b0v163)
  call void @vastitas_release_v1(ptr %b0v162)
  call void @vastitas_release_v1(ptr %b0v161)
  call void @vastitas_release_v1(ptr %b0v159)
  call void @vastitas_release_v1(ptr %b0v158)
  call void @vastitas_release_v1(ptr %b0v157)
  call void @vastitas_release_v1(ptr %b0v155)
  call void @vastitas_release_v1(ptr %b0v154)
  call void @vastitas_release_v1(ptr %b0v153)
  call void @vastitas_release_v1(ptr %b0v152)
  call void @vastitas_release_v1(ptr %b0v151)
  call void @vastitas_release_v1(ptr %b0v150)
  call void @vastitas_release_v1(ptr %b0v148)
  call void @vastitas_release_v1(ptr %b0v147)
  call void @vastitas_release_v1(ptr %b0v146)
  call void @vastitas_release_v1(ptr %b0v143)
  call void @vastitas_release_v1(ptr %b0v142)
  call void @vastitas_release_v1(ptr %b0v141)
  call void @vastitas_release_v1(ptr %b0v140)
  call void @vastitas_release_v1(ptr %b0v139)
  call void @vastitas_release_v1(ptr %b0v138)
  call void @vastitas_release_v1(ptr %b0v137)
  call void @vastitas_release_v1(ptr %b0v136)
  call void @vastitas_release_v1(ptr %b0v135)
  call void @vastitas_release_v1(ptr %b0v132)
  call void @vastitas_release_v1(ptr %b0v131)
  call void @vastitas_release_v1(ptr %b0v130)
  call void @vastitas_release_v1(ptr %b0v129)
  call void @vastitas_release_v1(ptr %b0v128)
  call void @vastitas_release_v1(ptr %b0v127)
  call void @vastitas_release_v1(ptr %b0v126)
  call void @vastitas_release_v1(ptr %b0v125)
  call void @vastitas_release_v1(ptr %b0v124)
  call void @vastitas_release_v1(ptr %b0v121)
  call void @vastitas_release_v1(ptr %b0v120)
  call void @vastitas_release_v1(ptr %b0v119)
  call void @vastitas_release_v1(ptr %b0v118)
  call void @vastitas_release_v1(ptr %b0v117)
  call void @vastitas_release_v1(ptr %b0v116)
  call void @vastitas_release_v1(ptr %b0v115)
  call void @vastitas_release_v1(ptr %b0v114)
  call void @vastitas_release_v1(ptr %b0v113)
  call void @vastitas_release_v1(ptr %b0v112)
  call void @vastitas_release_v1(ptr %b0v110)
  call void @vastitas_release_v1(ptr %b0v109)
  call void @vastitas_release_v1(ptr %b0v108)
  call void @vastitas_release_v1(ptr %b0v107)
  call void @vastitas_release_v1(ptr %b0v106)
  call void @vastitas_release_v1(ptr %b0v105)
  call void @vastitas_release_v1(ptr %b0v104)
  call void @vastitas_release_v1(ptr %b0v103)
  call void @vastitas_release_v1(ptr %b0v102)
  call void @vastitas_release_v1(ptr %b0v101)
  call void @vastitas_release_v1(ptr %b0v99)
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
  call void @vastitas_release_v1(ptr %b0v80)
  call void @vastitas_release_v1(ptr %b0v79)
  call void @vastitas_release_v1(ptr %b0v78)
  call void @vastitas_release_v1(ptr %b0v76)
  call void @vastitas_release_v1(ptr %b0v75)
  call void @vastitas_release_v1(ptr %b0v74)
  call void @vastitas_release_v1(ptr %b0v73)
  call void @vastitas_release_v1(ptr %b0v72)
  call void @vastitas_release_v1(ptr %b0v71)
  call void @vastitas_release_v1(ptr %b0v68)
  call void @vastitas_release_v1(ptr %b0v67)
  call void @vastitas_release_v1(ptr %b0v66)
  call void @vastitas_release_v1(ptr %b0v64)
  call void @vastitas_release_v1(ptr %b0v63)
  call void @vastitas_release_v1(ptr %b0v62)
  call void @vastitas_release_v1(ptr %b0v61)
  call void @vastitas_release_v1(ptr %b0v60)
  call void @vastitas_release_v1(ptr %b0v59)
  call void @vastitas_release_v1(ptr %b0v57)
  call void @vastitas_release_v1(ptr %b0v56)
  call void @vastitas_release_v1(ptr %b0v55)
  call void @vastitas_release_v1(ptr %b0v53)
  call void @vastitas_release_v1(ptr %b0v52)
  call void @vastitas_release_v1(ptr %b0v51)
  call void @vastitas_release_v1(ptr %b0v50)
  call void @vastitas_release_v1(ptr %b0v49)
  call void @vastitas_release_v1(ptr %b0v48)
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
  call void @vastitas_release_v1(ptr %b0v22)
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
  %b1v0 = phi ptr [ %b0v170, %e0_1 ]
  %b1v1 = phi ptr [ %b0v170, %e0_1 ]
  call void @vastitas_print_v1(ptr @show1, i64 8, i32 0, ptr %b1v0, i32 0)
  %b1v2 = call ptr @vastitas_int_decimal_v1(ptr @c10_1_2)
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
  %b2v0 = call ptr @vastitas_int_decimal_v1(ptr @c10_2_0)
  br label %e2_4
e2_4:
  br label %b4
; block ()
b3:
  %b3v0 = call ptr @vastitas_int_decimal_v1(ptr @c10_3_0)
  br label %e3_4
e3_4:
  br label %b4
; block (Int)
b4:
  %b4v0 = phi ptr [ %b2v0, %e2_4 ], [ %b3v0, %e3_4 ]
  ret ptr %b4v0
}
; flow -> Indexed
define internal ptr @vq_f11(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3, ptr %b0v4, ptr %b0v5) {
; block (Indexed, Indexed, Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v3, i32 6, ptr %b0v5)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v2, i32 6, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v6)
  ret ptr %b0v7
}
; flow -> Indexed
define internal ptr @vq_f12(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3, ptr %b0v4, ptr %b0v5) {
; block (Indexed, Indexed, Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v3, i32 6, ptr %b0v5)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v2, i32 6, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v6)
  ret ptr %b0v7
}
; flow -> Indexed
define internal ptr @vq_f13(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v3)
  ret ptr %b0v4
}
; flow -> Indexed
define internal ptr @vq_f14(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3, ptr %b0v4, ptr %b0v5) {
; block (Indexed, Indexed, Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p18, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v3, i32 6, ptr %b0v5)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v2, i32 6, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v6)
  ret ptr %b0v7
}
; flow -> Indexed
define internal ptr @vq_f15(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3, ptr %b0v4, ptr %b0v5, ptr %b0v6) {
; block (Indexed, Indexed, Indexed, Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v4, i32 6, ptr %b0v6)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 3, i32 6, ptr %b0v3, i32 6, ptr %b0v4, i32 6, ptr %b0v7)
  %b0v9 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p20, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v2, i32 6, ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v7)
  ret ptr %b0v9
}
; flow -> Indexed
define internal ptr @vq_f16(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p24, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f17(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p25, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f18(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f19(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p29, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v3)
  ret ptr %b0v4
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f10()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  %final = call i32 @vastitas_output_finish_v1(i32 %status)
  ret i32 %final
}
