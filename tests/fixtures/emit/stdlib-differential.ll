target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare void @vastitas_print_v1(ptr, i64, i32, ptr, i32)
declare i32 @vastitas_output_finish_v1(i32)
@show1 = private constant [8 x i8] c"\66\61\69\6C\75\72\65\73"
declare void @vastitas_initialize_primitives_v1()
declare i32 @vastitas_exit_status_v1(ptr)
declare void @vastitas_retain_v1(ptr)
declare void @vastitas_release_v1(ptr)
declare ptr @vastitas_int_add_v1(ptr, ptr)
declare ptr @vastitas_int_sub_v1(ptr, ptr)
declare ptr @vastitas_int_mul_v1(ptr, ptr)
declare ptr @vastitas_int_neg_v1(ptr)
declare ptr @vastitas_int_decimal_v1(ptr)
declare i32 @vastitas_int_lt_v1(ptr, ptr)
declare i32 @vastitas_int_le_v1(ptr, ptr)
declare i32 @vastitas_int_ge_v1(ptr, ptr)
declare ptr @vastitas_nat_add_v1(ptr, ptr)
declare ptr @vastitas_nat_sub_v1(ptr, ptr)
declare ptr @vastitas_nat_mul_v1(ptr, ptr)
declare i32 @vastitas_nat_le_v1(ptr, ptr)
declare i32 @vastitas_nat_ge_v1(ptr, ptr)
declare ptr @vastitas_nat_to_int_v1(ptr)
declare ptr @vastitas_int_pair_first_v1(ptr)
declare i32 @vastitas_int_eq_v1(ptr, ptr)
declare ptr @vastitas_int_pair_second_v1(ptr)
declare ptr @vastitas_nat_pair_v1(ptr, ptr)
declare ptr @vastitas_int_pair_v1(ptr, ptr)
@p0 = private constant [2 x i8] c"0\00"
@p1 = private constant [2 x i8] c"2\00"
@p2 = private constant [2 x i8] c"0\00"
@p3 = private constant [2 x i8] c"2\00"
@p4 = private constant [3 x i8] c"15\00"
@p5 = private constant [3 x i8] c"17\00"
@p6 = private constant [3 x i8] c"21\00"
@p7 = private constant [3 x i8] c"22\00"
@p8 = private constant [3 x i8] c"22\00"
@p9 = private constant [3 x i8] c"23\00"
@p10 = private constant [3 x i8] c"17\00"
@p11 = private constant [29 x i8] c"14 1 0 2 1 1 1 1 1 1 1 2 1 1\00"
@p12 = private constant [31 x i8] c"14 2 0 1 2 2 2 0 1 1 2 0 1 1 1\00"
@p13 = private constant [3 x i8] c"20\00"
@p14 = private constant [3 x i8] c"20\00"
@p15 = private constant [5 x i8] c"24 0\00"
@p16 = private constant [5 x i8] c"24 0\00"
@p17 = private constant [5 x i8] c"24 1\00"
@p18 = private constant [5 x i8] c"24 0\00"
@p19 = private constant [5 x i8] c"24 1\00"
@p20 = private constant [25 x i8] c"30 2 2 2 1 1 1 2 1 1 1 1\00"
@p21 = private constant [27 x i8] c"30 2 2 1 1 -1 1 2 -1 1 2 1\00"
@p22 = private constant [3 x i8] c"19\00"
@p23 = private constant [3 x i8] c"25\00"
@p24 = private constant [3 x i8] c"20\00"
@p25 = private constant [3 x i8] c"19\00"
@p26 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p27 = private constant [3 x i8] c"19\00"
@p28 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p29 = private constant [3 x i8] c"19\00"
@p30 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p31 = private constant [3 x i8] c"20\00"
@p32 = private constant [3 x i8] c"19\00"
@p33 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p34 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p35 = private constant [3 x i8] c"19\00"
@p36 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p37 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p38 = private constant [3 x i8] c"19\00"
@p39 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p40 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p41 = private constant [3 x i8] c"19\00"
@p42 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p43 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p44 = private constant [3 x i8] c"49\00"
declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_pair_v1(ptr, i32, ...)
declare i32 @vastitas_primitive_bool_v1(ptr, i32, ...)
; flow -> Indexed
define internal ptr @vq_f0(ptr %b0v0) {
; block (Nat)
b0:
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 1, i32 1, ptr %b0v0)
  %b0v2 = bitcast ptr %b0v1 to ptr
  call void @vastitas_retain_v1(ptr %b0v2)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 1, i32 6, ptr %b0v2)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p44, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v1)
  ret ptr %b0v4
}
; flow -> Indexed
define internal ptr @vq_f1(ptr %b0v0) {
; block (Nat)
b0:
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 1, i32 1, ptr %b0v0)
  %b0v2 = bitcast ptr %b0v1 to ptr
  call void @vastitas_retain_v1(ptr %b0v2)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 1, i32 6, ptr %b0v2)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p44, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v1)
  ret ptr %b0v4
}
; flow -> Int
define internal ptr @vq_f2(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vastitas_int_add_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f3(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vastitas_int_sub_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f4(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vastitas_int_mul_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f5(ptr %b0v0) {
; block (Int)
b0:
  %b0v1 = call ptr @vastitas_int_neg_v1(ptr %b0v0)
  ret ptr %b0v1
}
; flow -> Int
@c6_0_1 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f6(ptr %b0v0) {
; block (Int)
b0:
  %b0v1 = call ptr @vastitas_int_decimal_v1(ptr @c6_0_1)
  %b0v2 = call i32 @vastitas_int_lt_v1(ptr %b0v0, ptr %b0v1)
  %cond0 = icmp ne i32 %b0v2, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  call void @vastitas_retain_v1(ptr %b0v0)
  call void @vastitas_release_v1(ptr %b0v1)
  br label %b1
e0_2:
  call void @vastitas_retain_v1(ptr %b0v0)
  call void @vastitas_release_v1(ptr %b0v1)
  br label %b2
; block (Int)
b1:
  %b1v0 = phi ptr [ %b0v0, %e0_1 ]
  %b1v1 = call ptr @vastitas_int_neg_v1(ptr %b1v0)
  br label %e1_3
e1_3:
  call void @vastitas_release_v1(ptr %b1v0)
  br label %b3
; block (Int)
b2:
  %b2v0 = phi ptr [ %b0v0, %e0_2 ]
  br label %e2_3
e2_3:
  br label %b3
; block (Int)
b3:
  %b3v0 = phi ptr [ %b1v1, %e1_3 ], [ %b2v0, %e2_3 ]
  ret ptr %b3v0
}
; flow -> Int
define internal ptr @vq_f7(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call i32 @vastitas_int_le_v1(ptr %b0v0, ptr %b0v1)
  %cond0 = icmp ne i32 %b0v2, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  call void @vastitas_retain_v1(ptr %b0v0)
  br label %b1
e0_2:
  call void @vastitas_retain_v1(ptr %b0v1)
  br label %b2
; block (Int)
b1:
  %b1v0 = phi ptr [ %b0v0, %e0_1 ]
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
define internal ptr @vq_f8(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call i32 @vastitas_int_ge_v1(ptr %b0v0, ptr %b0v1)
  %cond0 = icmp ne i32 %b0v2, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  call void @vastitas_retain_v1(ptr %b0v0)
  br label %b1
e0_2:
  call void @vastitas_retain_v1(ptr %b0v1)
  br label %b2
; block (Int)
b1:
  %b1v0 = phi ptr [ %b0v0, %e0_1 ]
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
; flow -> Nat
define internal ptr @vq_f9(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vastitas_nat_add_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Nat
define internal ptr @vq_f10(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vastitas_nat_sub_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Nat
define internal ptr @vq_f11(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vastitas_nat_mul_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Nat
define internal ptr @vq_f12(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call i32 @vastitas_nat_le_v1(ptr %b0v0, ptr %b0v1)
  %cond0 = icmp ne i32 %b0v2, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  call void @vastitas_retain_v1(ptr %b0v0)
  br label %b1
e0_2:
  call void @vastitas_retain_v1(ptr %b0v1)
  br label %b2
; block (Nat)
b1:
  %b1v0 = phi ptr [ %b0v0, %e0_1 ]
  br label %e1_3
e1_3:
  br label %b3
; block (Nat)
b2:
  %b2v0 = phi ptr [ %b0v1, %e0_2 ]
  br label %e2_3
e2_3:
  br label %b3
; block (Nat)
b3:
  %b3v0 = phi ptr [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]
  ret ptr %b3v0
}
; flow -> Nat
define internal ptr @vq_f13(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call i32 @vastitas_nat_ge_v1(ptr %b0v0, ptr %b0v1)
  %cond0 = icmp ne i32 %b0v2, 0
  br i1 %cond0, label %e0_1, label %e0_2
e0_1:
  call void @vastitas_retain_v1(ptr %b0v0)
  br label %b1
e0_2:
  call void @vastitas_retain_v1(ptr %b0v1)
  br label %b2
; block (Nat)
b1:
  %b1v0 = phi ptr [ %b0v0, %e0_1 ]
  br label %e1_3
e1_3:
  br label %b3
; block (Nat)
b2:
  %b2v0 = phi ptr [ %b0v1, %e0_2 ]
  br label %e2_3
e2_3:
  br label %b3
; block (Nat)
b3:
  %b3v0 = phi ptr [ %b1v0, %e1_3 ], [ %b2v0, %e2_3 ]
  ret ptr %b3v0
}
; flow -> Int
define internal ptr @vq_f14(ptr %b0v0) {
; block (Nat)
b0:
  %b0v1 = call ptr @vastitas_nat_to_int_v1(ptr %b0v0)
  ret ptr %b0v1
}
; flow -> Bool
@c15_0_1 = private constant [2 x i8] c"0\00"
@c15_0_3 = private constant [6 x i8] c"55295\00"
@c15_0_6 = private constant [6 x i8] c"57344\00"
@c15_0_8 = private constant [8 x i8] c"1114111\00"
define internal i32 @vq_f15(ptr %b0v0) {
; block (Int)
b0:
  %b0v1 = call ptr @vastitas_int_decimal_v1(ptr @c15_0_1)
  %b0v2 = call i32 @vastitas_int_le_v1(ptr %b0v1, ptr %b0v0)
  %b0v3 = call ptr @vastitas_int_decimal_v1(ptr @c15_0_3)
  %b0v4 = call i32 @vastitas_int_le_v1(ptr %b0v0, ptr %b0v3)
  %b0v5 = and i32 %b0v2, %b0v4
  %b0v6 = call ptr @vastitas_int_decimal_v1(ptr @c15_0_6)
  %b0v7 = call i32 @vastitas_int_le_v1(ptr %b0v6, ptr %b0v0)
  %b0v8 = call ptr @vastitas_int_decimal_v1(ptr @c15_0_8)
  %b0v9 = call i32 @vastitas_int_le_v1(ptr %b0v0, ptr %b0v8)
  %b0v10 = and i32 %b0v7, %b0v9
  %b0v11 = or i32 %b0v5, %b0v10
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v1)
  ret i32 %b0v11
}
; flow -> Int
@c16_1_1 = private constant [4 x i8] c"127\00"
@c16_2_0 = private constant [2 x i8] c"1\00"
@c16_3_1 = private constant [5 x i8] c"2047\00"
@c16_4_0 = private constant [2 x i8] c"2\00"
@c16_5_1 = private constant [6 x i8] c"65535\00"
@c16_6_0 = private constant [2 x i8] c"3\00"
@c16_7_0 = private constant [2 x i8] c"4\00"
@c16_11_0 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f16(ptr %b0v0) {
; block (Int)
b0:
  %b0v1 = call i32 @vq_f15(ptr %b0v0)
  %cond0 = icmp ne i32 %b0v1, 0
  br i1 %cond0, label %e0_1, label %e0_11
e0_1:
  call void @vastitas_retain_v1(ptr %b0v0)
  br label %b1
e0_11:
  br label %b11
; block (Int)
b1:
  %b1v0 = phi ptr [ %b0v0, %e0_1 ]
  %b1v1 = call ptr @vastitas_int_decimal_v1(ptr @c16_1_1)
  %b1v2 = call i32 @vastitas_int_le_v1(ptr %b1v0, ptr %b1v1)
  %cond1 = icmp ne i32 %b1v2, 0
  br i1 %cond1, label %e1_2, label %e1_3
e1_2:
  call void @vastitas_release_v1(ptr %b1v1)
  call void @vastitas_release_v1(ptr %b1v0)
  br label %b2
e1_3:
  call void @vastitas_release_v1(ptr %b1v1)
  br label %b3
; block ()
b2:
  %b2v0 = call ptr @vastitas_int_decimal_v1(ptr @c16_2_0)
  br label %e2_10
e2_10:
  br label %b10
; block (Int)
b3:
  %b3v0 = phi ptr [ %b1v0, %e1_3 ]
  %b3v1 = call ptr @vastitas_int_decimal_v1(ptr @c16_3_1)
  %b3v2 = call i32 @vastitas_int_le_v1(ptr %b3v0, ptr %b3v1)
  %cond3 = icmp ne i32 %b3v2, 0
  br i1 %cond3, label %e3_4, label %e3_5
e3_4:
  call void @vastitas_release_v1(ptr %b3v1)
  call void @vastitas_release_v1(ptr %b3v0)
  br label %b4
e3_5:
  call void @vastitas_release_v1(ptr %b3v1)
  br label %b5
; block ()
b4:
  %b4v0 = call ptr @vastitas_int_decimal_v1(ptr @c16_4_0)
  br label %e4_9
e4_9:
  br label %b9
; block (Int)
b5:
  %b5v0 = phi ptr [ %b3v0, %e3_5 ]
  %b5v1 = call ptr @vastitas_int_decimal_v1(ptr @c16_5_1)
  %b5v2 = call i32 @vastitas_int_le_v1(ptr %b5v0, ptr %b5v1)
  %cond5 = icmp ne i32 %b5v2, 0
  br i1 %cond5, label %e5_6, label %e5_7
e5_6:
  call void @vastitas_release_v1(ptr %b5v1)
  call void @vastitas_release_v1(ptr %b5v0)
  br label %b6
e5_7:
  call void @vastitas_release_v1(ptr %b5v1)
  call void @vastitas_release_v1(ptr %b5v0)
  br label %b7
; block ()
b6:
  %b6v0 = call ptr @vastitas_int_decimal_v1(ptr @c16_6_0)
  br label %e6_8
e6_8:
  br label %b8
; block ()
b7:
  %b7v0 = call ptr @vastitas_int_decimal_v1(ptr @c16_7_0)
  br label %e7_8
e7_8:
  br label %b8
; block (Int)
b8:
  %b8v0 = phi ptr [ %b6v0, %e6_8 ], [ %b7v0, %e7_8 ]
  br label %e8_9
e8_9:
  br label %b9
; block (Int)
b9:
  %b9v0 = phi ptr [ %b4v0, %e4_9 ], [ %b8v0, %e8_9 ]
  br label %e9_10
e9_10:
  br label %b10
; block (Int)
b10:
  %b10v0 = phi ptr [ %b2v0, %e2_10 ], [ %b9v0, %e9_10 ]
  br label %e10_12
e10_12:
  br label %b12
; block ()
b11:
  %b11v0 = call ptr @vastitas_int_decimal_v1(ptr @c16_11_0)
  br label %e11_12
e11_12:
  br label %b12
; block (Int)
b12:
  %b12v0 = phi ptr [ %b10v0, %e10_12 ], [ %b11v0, %e11_12 ]
  ret ptr %b12v0
}
; flow -> Int
@c17_1_0 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f17(i32 %b0v0, ptr %b0v1) {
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
  %b1v0 = call ptr @vastitas_int_decimal_v1(ptr @c17_1_0)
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
define internal i32 @vq_f18(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Pair<Int>, Int, Int)
b0:
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v0)
  %b0v4 = call i32 @vastitas_int_eq_v1(ptr %b0v3, ptr %b0v1)
  %b0v5 = call ptr @vastitas_int_pair_second_v1(ptr %b0v0)
  %b0v6 = call i32 @vastitas_int_eq_v1(ptr %b0v5, ptr %b0v2)
  %b0v7 = and i32 %b0v4, %b0v6
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v3)
  ret i32 %b0v7
}
; flow -> Indexed
@c19_0_3 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f19(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_decimal_v1(ptr @c19_0_3)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p24, i32 2, i32 6, ptr %b0v2, i32 0, ptr %b0v3)
  %b0v5 = call ptr @vq_f33(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 1, i32 6, ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v6
}
; flow -> Int
@c20_0_0 = private constant [2 x i8] c"3\00"
@c20_0_2 = private constant [3 x i8] c"18\00"
@c20_0_4 = private constant [2 x i8] c"1\00"
@c20_0_17 = private constant [2 x i8] c"1\00"
@c20_0_18 = private constant [2 x i8] c"2\00"
@c20_0_22 = private constant [2 x i8] c"1\00"
@c20_0_28 = private constant [3 x i8] c"12\00"
@c20_0_29 = private constant [2 x i8] c"1\00"
@c20_0_31 = private constant [2 x i8] c"1\00"
@c20_0_39 = private constant [2 x i8] c"2\00"
@c20_0_43 = private constant [2 x i8] c"3\00"
@c20_0_48 = private constant [2 x i8] c"4\00"
@c20_0_57 = private constant [2 x i8] c"5\00"
@c20_0_60 = private constant [3 x i8] c"17\00"
@c20_0_62 = private constant [2 x i8] c"1\00"
@c20_0_71 = private constant [2 x i8] c"6\00"
@c20_0_75 = private constant [2 x i8] c"2\00"
@c20_0_76 = private constant [2 x i8] c"1\00"
@c20_0_79 = private constant [2 x i8] c"1\00"
@c20_0_80 = private constant [2 x i8] c"1\00"
@c20_0_83 = private constant [2 x i8] c"7\00"
@c20_0_87 = private constant [2 x i8] c"1\00"
@c20_0_88 = private constant [2 x i8] c"1\00"
@c20_0_91 = private constant [2 x i8] c"0\00"
@c20_0_92 = private constant [2 x i8] c"1\00"
@c20_0_95 = private constant [2 x i8] c"8\00"
@c20_0_100 = private constant [2 x i8] c"9\00"
@c20_0_104 = private constant [2 x i8] c"2\00"
@c20_0_105 = private constant [2 x i8] c"1\00"
@c20_0_107 = private constant [3 x i8] c"10\00"
@c20_0_110 = private constant [2 x i8] c"1\00"
@c20_0_111 = private constant [2 x i8] c"0\00"
@c20_0_114 = private constant [3 x i8] c"11\00"
@c20_1_2 = private constant [2 x i8] c"0\00"
@c20_2_0 = private constant [2 x i8] c"0\00"
@c20_3_0 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f20() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_0)
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 1, i32 0, ptr %b0v0)
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_2)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 1, i32 0, ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_4)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 2, i32 6, ptr %b0v3, i32 0, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v7)
  %b0v9 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v10 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v9, i32 6, ptr %b0v1)
  %b0v11 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v12 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p25, i32 2, i32 6, ptr %b0v11, i32 6, ptr %b0v10)
  %b0v13 = call ptr @vq_f34(ptr %b0v10, ptr %b0v12, ptr %b0v5)
  %b0v14 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v15 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 2, i32 6, ptr %b0v14, i32 6, ptr %b0v1)
  %b0v16 = call ptr @vq_f35(ptr %b0v1, ptr %b0v15, ptr %b0v13)
  %b0v17 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_17)
  %b0v18 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_18)
  %b0v19 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 2, i32 0, ptr %b0v17, i32 0, ptr %b0v18)
  %b0v20 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v21 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p29, i32 2, i32 6, ptr %b0v20, i32 6, ptr %b0v19)
  %b0v22 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_22)
  %b0v23 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p31, i32 2, i32 6, ptr %b0v21, i32 0, ptr %b0v22)
  %b0v24 = call ptr @vq_f36(ptr %b0v19, ptr %b0v21, ptr %b0v23)
  %b0v25 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v26 = call ptr @vq_f19(ptr %b0v25, ptr %b0v19)
  %b0v27 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p15, i32 1, i32 6, ptr %b0v16)
  %b0v28 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_28)
  %b0v29 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_29)
  %b0v30 = call i32 @vq_f18(ptr %b0v27, ptr %b0v28, ptr %b0v29)
  %b0v31 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_31)
  %b0v32 = call ptr @vq_f17(i32 %b0v30, ptr %b0v31)
  %b0v33 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v34 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p32, i32 2, i32 6, ptr %b0v33, i32 6, ptr %b0v1)
  %b0v35 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v36 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p32, i32 2, i32 6, ptr %b0v35, i32 6, ptr %b0v34)
  %b0v37 = call ptr @vq_f37(ptr %b0v1, ptr %b0v34, ptr %b0v36, ptr %b0v5)
  %b0v38 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p7, i32 2, i32 6, ptr %b0v16, i32 6, ptr %b0v37)
  %b0v39 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_39)
  %b0v40 = call ptr @vq_f17(i32 %b0v38, ptr %b0v39)
  %b0v41 = call ptr @vastitas_int_add_v1(ptr %b0v32, ptr %b0v40)
  %b0v42 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p6, i32 2, i32 6, ptr %b0v16, i32 6, ptr %b0v1)
  %b0v43 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_43)
  %b0v44 = call ptr @vq_f17(i32 %b0v42, ptr %b0v43)
  %b0v45 = call ptr @vastitas_int_add_v1(ptr %b0v41, ptr %b0v44)
  %b0v46 = call ptr @vq_f38(ptr %b0v1, ptr %b0v5)
  %b0v47 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p7, i32 2, i32 6, ptr %b0v46, i32 6, ptr %b0v16)
  %b0v48 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_48)
  %b0v49 = call ptr @vq_f17(i32 %b0v47, ptr %b0v48)
  %b0v50 = call ptr @vastitas_int_add_v1(ptr %b0v45, ptr %b0v49)
  %b0v51 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v52 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p38, i32 2, i32 6, ptr %b0v51, i32 6, ptr %b0v1)
  %b0v53 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v54 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p38, i32 2, i32 6, ptr %b0v53, i32 6, ptr %b0v52)
  %b0v55 = call ptr @vq_f39(ptr %b0v1, ptr %b0v52, ptr %b0v54, ptr %b0v5)
  %b0v56 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p7, i32 2, i32 6, ptr %b0v55, i32 6, ptr %b0v16)
  %b0v57 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_57)
  %b0v58 = call ptr @vq_f17(i32 %b0v56, ptr %b0v57)
  %b0v59 = call ptr @vastitas_int_add_v1(ptr %b0v50, ptr %b0v58)
  %b0v60 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_60)
  %b0v61 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 1, i32 0, ptr %b0v60)
  %b0v62 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_62)
  %b0v63 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 2, i32 6, ptr %b0v61, i32 0, ptr %b0v62)
  %b0v64 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v65 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p41, i32 2, i32 6, ptr %b0v64, i32 6, ptr %b0v1)
  %b0v66 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v67 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p41, i32 2, i32 6, ptr %b0v66, i32 6, ptr %b0v65)
  %b0v68 = call ptr @vq_f40(ptr %b0v1, ptr %b0v65, ptr %b0v67, ptr %b0v63)
  %b0v69 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p6, i32 2, i32 6, ptr %b0v68, i32 6, ptr %b0v1)
  %b0v70 = xor i32 %b0v69, 1
  %b0v71 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_71)
  %b0v72 = call ptr @vq_f17(i32 %b0v70, ptr %b0v71)
  %b0v73 = call ptr @vastitas_int_add_v1(ptr %b0v59, ptr %b0v72)
  %b0v74 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p16, i32 1, i32 6, ptr %b0v24)
  %b0v75 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_75)
  %b0v76 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_76)
  %b0v77 = call i32 @vq_f18(ptr %b0v74, ptr %b0v75, ptr %b0v76)
  %b0v78 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p17, i32 1, i32 6, ptr %b0v24)
  %b0v79 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_79)
  %b0v80 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_80)
  %b0v81 = call i32 @vq_f18(ptr %b0v78, ptr %b0v79, ptr %b0v80)
  %b0v82 = and i32 %b0v77, %b0v81
  %b0v83 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_83)
  %b0v84 = call ptr @vq_f17(i32 %b0v82, ptr %b0v83)
  %b0v85 = call ptr @vastitas_int_add_v1(ptr %b0v73, ptr %b0v84)
  %b0v86 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p18, i32 1, i32 6, ptr %b0v26)
  %b0v87 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_87)
  %b0v88 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_88)
  %b0v89 = call i32 @vq_f18(ptr %b0v86, ptr %b0v87, ptr %b0v88)
  %b0v90 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p19, i32 1, i32 6, ptr %b0v26)
  %b0v91 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_91)
  %b0v92 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_92)
  %b0v93 = call i32 @vq_f18(ptr %b0v90, ptr %b0v91, ptr %b0v92)
  %b0v94 = and i32 %b0v89, %b0v93
  %b0v95 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_95)
  %b0v96 = call ptr @vq_f17(i32 %b0v94, ptr %b0v95)
  %b0v97 = call ptr @vastitas_int_add_v1(ptr %b0v85, ptr %b0v96)
  %b0v98 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p20, i32 1, i32 6, ptr %b0v26)
  %b0v99 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p7, i32 2, i32 6, ptr %b0v98, i32 6, ptr %b0v24)
  %b0v100 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_100)
  %b0v101 = call ptr @vq_f17(i32 %b0v99, ptr %b0v100)
  %b0v102 = call ptr @vastitas_int_add_v1(ptr %b0v97, ptr %b0v101)
  %b0v103 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p9, i32 2, i32 6, ptr %b0v24, i32 6, ptr %b0v26)
  %b0v104 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_104)
  %b0v105 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_105)
  %b0v106 = call i32 @vq_f18(ptr %b0v103, ptr %b0v104, ptr %b0v105)
  %b0v107 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_107)
  %b0v108 = call ptr @vq_f17(i32 %b0v106, ptr %b0v107)
  %b0v109 = call ptr @vastitas_int_add_v1(ptr %b0v102, ptr %b0v108)
  %b0v110 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_110)
  %b0v111 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_111)
  %b0v112 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 3, i32 6, ptr %b0v19, i32 0, ptr %b0v110, i32 0, ptr %b0v111)
  %b0v113 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p8, i32 2, i32 6, ptr %b0v26, i32 6, ptr %b0v112)
  %b0v114 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_114)
  %b0v115 = call ptr @vq_f17(i32 %b0v113, ptr %b0v114)
  %b0v116 = call ptr @vastitas_int_add_v1(ptr %b0v109, ptr %b0v115)
  br label %e0_1
e0_1:
  call void @vastitas_retain_v1(ptr %b0v116)
  call void @vastitas_release_v1(ptr %b0v115)
  call void @vastitas_release_v1(ptr %b0v114)
  call void @vastitas_release_v1(ptr %b0v112)
  call void @vastitas_release_v1(ptr %b0v111)
  call void @vastitas_release_v1(ptr %b0v110)
  call void @vastitas_release_v1(ptr %b0v109)
  call void @vastitas_release_v1(ptr %b0v108)
  call void @vastitas_release_v1(ptr %b0v107)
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
  call void @vastitas_release_v1(ptr %b0v65)
  call void @vastitas_release_v1(ptr %b0v64)
  call void @vastitas_release_v1(ptr %b0v63)
  call void @vastitas_release_v1(ptr %b0v62)
  call void @vastitas_release_v1(ptr %b0v61)
  call void @vastitas_release_v1(ptr %b0v60)
  call void @vastitas_release_v1(ptr %b0v59)
  call void @vastitas_release_v1(ptr %b0v58)
  call void @vastitas_release_v1(ptr %b0v57)
  call void @vastitas_release_v1(ptr %b0v55)
  call void @vastitas_release_v1(ptr %b0v54)
  call void @vastitas_release_v1(ptr %b0v53)
  call void @vastitas_release_v1(ptr %b0v52)
  call void @vastitas_release_v1(ptr %b0v51)
  call void @vastitas_release_v1(ptr %b0v50)
  call void @vastitas_release_v1(ptr %b0v49)
  call void @vastitas_release_v1(ptr %b0v48)
  call void @vastitas_release_v1(ptr %b0v46)
  call void @vastitas_release_v1(ptr %b0v45)
  call void @vastitas_release_v1(ptr %b0v44)
  call void @vastitas_release_v1(ptr %b0v43)
  call void @vastitas_release_v1(ptr %b0v41)
  call void @vastitas_release_v1(ptr %b0v40)
  call void @vastitas_release_v1(ptr %b0v39)
  call void @vastitas_release_v1(ptr %b0v37)
  call void @vastitas_release_v1(ptr %b0v36)
  call void @vastitas_release_v1(ptr %b0v35)
  call void @vastitas_release_v1(ptr %b0v34)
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
  %b1v0 = phi ptr [ %b0v116, %e0_1 ]
  %b1v1 = phi ptr [ %b0v116, %e0_1 ]
  call void @vastitas_print_v1(ptr @show1, i64 8, i32 0, ptr %b1v0, i32 0)
  %b1v2 = call ptr @vastitas_int_decimal_v1(ptr @c20_1_2)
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
  %b2v0 = call ptr @vastitas_int_decimal_v1(ptr @c20_2_0)
  br label %e2_4
e2_4:
  br label %b4
; block ()
b3:
  %b3v0 = call ptr @vastitas_int_decimal_v1(ptr @c20_3_0)
  br label %e3_4
e3_4:
  br label %b4
; block (Int)
b4:
  %b4v0 = phi ptr [ %b2v0, %e2_4 ], [ %b3v0, %e3_4 ]
  ret ptr %b4v0
}
; flow -> Pair<Nat>
define internal ptr @vq_f21(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vastitas_nat_pair_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Pair<Int>
define internal ptr @vq_f22(ptr %b0v0, ptr %b0v1) {
; block (Nat, Int)
b0:
  %b0v2 = call ptr @vastitas_nat_to_int_v1(ptr %b0v0)
  %b0v3 = call ptr @vastitas_int_pair_v1(ptr %b0v2, ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Pair<Int>
define internal ptr @vq_f23(ptr %b0v0, ptr %b0v1) {
; block (Int, Nat)
b0:
  %b0v2 = call ptr @vastitas_nat_to_int_v1(ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_v1(ptr %b0v0, ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Pair<Int>
define internal ptr @vq_f24(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vastitas_int_pair_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Nat
define internal ptr @vq_f25(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vq_f9(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f26(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vq_f2(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f27(ptr %b0v0, ptr %b0v1) {
; block (Nat, Int)
b0:
  %b0v2 = call ptr @vq_f22(ptr %b0v0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v2)
  %b0v5 = call ptr @vq_f26(ptr %b0v3, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v5
}
; flow -> Int
define internal ptr @vq_f28(ptr %b0v0, ptr %b0v1) {
; block (Int, Nat)
b0:
  %b0v2 = call ptr @vq_f23(ptr %b0v0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v2)
  %b0v5 = call ptr @vq_f26(ptr %b0v3, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v5
}
; flow -> Nat
define internal ptr @vq_f29(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vq_f13(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f30(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vq_f8(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f31(ptr %b0v0, ptr %b0v1) {
; block (Nat, Int)
b0:
  %b0v2 = call ptr @vq_f22(ptr %b0v0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v2)
  %b0v5 = call ptr @vq_f30(ptr %b0v3, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v5
}
; flow -> Int
define internal ptr @vq_f32(ptr %b0v0, ptr %b0v1) {
; block (Int, Nat)
b0:
  %b0v2 = call ptr @vq_f23(ptr %b0v0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v2)
  %b0v5 = call ptr @vq_f30(ptr %b0v3, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f33(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p23, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v3)
  ret ptr %b0v4
}
; flow -> Indexed
define internal ptr @vq_f34(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p26, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f35(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p28, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f36(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p30, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f37(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p34, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f38(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p35, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v0)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p35, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v3)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p37, i32 3, i32 6, ptr %b0v3, i32 6, ptr %b0v5, i32 6, ptr %b0v1)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p36, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v3, i32 6, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v7
}
; flow -> Indexed
define internal ptr @vq_f39(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p40, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p39, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f40(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p43, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p42, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f20()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  %final = call i32 @vastitas_output_finish_v1(i32 %status)
  ret i32 %final
}
