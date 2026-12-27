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
@p4 = private constant [3 x i8] c"20\00"
@p5 = private constant [3 x i8] c"20\00"
@p6 = private constant [3 x i8] c"20\00"
@p7 = private constant [5 x i8] c"24 0\00"
@p8 = private constant [5 x i8] c"24 0\00"
@p9 = private constant [5 x i8] c"24 1\00"
@p10 = private constant [5 x i8] c"24 0\00"
@p11 = private constant [5 x i8] c"24 1\00"
@p12 = private constant [29 x i8] c"14 1 0 2 1 1 1 1 1 1 1 2 1 1\00"
@p13 = private constant [31 x i8] c"14 2 0 1 2 2 2 0 1 1 2 0 1 1 1\00"
@p14 = private constant [19 x i8] c"14 1 0 1 1 1 2 2 1\00"
@p15 = private constant [19 x i8] c"14 1 0 1 1 1 2 1 1\00"
@p16 = private constant [19 x i8] c"14 1 0 1 1 1 1 1 1\00"
@p17 = private constant [33 x i8] c"14 2 0 2 1 2 1 0 1 1 1 2 0 1 1 1\00"
@p18 = private constant [43 x i8] c"14 2 0 2 2 2 1 0 1 1 2 0 1 1 1 1 2 0 1 1 1\00"
@p19 = private constant [43 x i8] c"14 2 0 2 1 2 1 0 1 1 2 2 1 0 1 1 2 0 1 1 1\00"
@p20 = private constant [25 x i8] c"30 2 2 1 1 0 1 2 0 1 1 1\00"
@p21 = private constant [25 x i8] c"30 2 2 2 1 1 1 2 1 1 1 1\00"
@p22 = private constant [25 x i8] c"30 2 2 1 1 0 1 2 0 1 1 1\00"
@p23 = private constant [27 x i8] c"30 2 2 1 1 -1 1 2 -1 1 2 1\00"
@p24 = private constant [3 x i8] c"15\00"
@p25 = private constant [3 x i8] c"16\00"
@p26 = private constant [3 x i8] c"18\00"
@p27 = private constant [3 x i8] c"17\00"
@p28 = private constant [3 x i8] c"17\00"
@p29 = private constant [3 x i8] c"21\00"
@p30 = private constant [3 x i8] c"22\00"
@p31 = private constant [3 x i8] c"22\00"
@p32 = private constant [3 x i8] c"23\00"
@p33 = private constant [25 x i8] c"30 2 2 1 1 0 1 2 0 1 1 1\00"
@p34 = private constant [27 x i8] c"30 2 2 1 1 -1 1 2 -1 1 2 1\00"
@p35 = private constant [26 x i8] c"30 2 2 1 1 0 1 2 0 1 -1 1\00"
@p36 = private constant [3 x i8] c"19\00"
@p37 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p38 = private constant [3 x i8] c"19\00"
@p39 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p40 = private constant [3 x i8] c"19\00"
@p41 = private constant [3 x i8] c"25\00"
@p42 = private constant [3 x i8] c"20\00"
@p43 = private constant [3 x i8] c"19\00"
@p44 = private constant [3 x i8] c"25\00"
@p45 = private constant [3 x i8] c"20\00"
@p46 = private constant [3 x i8] c"19\00"
@p47 = private constant [3 x i8] c"25\00"
@p48 = private constant [3 x i8] c"20\00"
@p49 = private constant [3 x i8] c"19\00"
@p50 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p51 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p52 = private constant [3 x i8] c"19\00"
@p53 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p54 = private constant [3 x i8] c"19\00"
@p55 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p56 = private constant [3 x i8] c"19\00"
@p57 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p58 = private constant [3 x i8] c"20\00"
@p59 = private constant [3 x i8] c"19\00"
@p60 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p61 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p62 = private constant [3 x i8] c"19\00"
@p63 = private constant [3 x i8] c"25\00"
@p64 = private constant [3 x i8] c"19\00"
@p65 = private constant [19 x i8] c"48 1 1 1 1 1 1 4 1\00"
@p66 = private constant [3 x i8] c"19\00"
@p67 = private constant [19 x i8] c"48 1 1 1 1 1 0 1 1\00"
@p68 = private constant [3 x i8] c"19\00"
@p69 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p70 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p71 = private constant [3 x i8] c"19\00"
@p72 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p73 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p74 = private constant [3 x i8] c"19\00"
@p75 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p76 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p77 = private constant [3 x i8] c"19\00"
@p78 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p79 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p80 = private constant [3 x i8] c"19\00"
@p81 = private constant [19 x i8] c"48 1 1 1 1 1 1 2 1\00"
@p82 = private constant [3 x i8] c"19\00"
@p83 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p84 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p85 = private constant [19 x i8] c"48 1 1 1 1 1 1 2 1\00"
@p86 = private constant [3 x i8] c"19\00"
@p87 = private constant [39 x i8] c"48 2 2 2 1 2 0 0 1 1 0 2 0 1 2 0 0 1 1\00"
@p88 = private constant [3 x i8] c"19\00"
@p89 = private constant [49 x i8] c"48 2 2 2 1 2 0 0 1 1 0 2 1 2 0 0 1 1 1 2 0 0 1 1\00"
@p90 = private constant [49 x i8] c"48 2 2 2 1 2 0 0 1 1 1 2 0 0 1 1 2 0 1 2 0 0 1 1\00"
@p91 = private constant [3 x i8] c"19\00"
@p92 = private constant [49 x i8] c"48 2 2 2 1 2 0 0 1 1 1 2 0 0 1 1 2 0 1 2 0 0 1 1\00"
@p93 = private constant [49 x i8] c"48 2 2 2 1 2 0 0 1 1 0 2 1 2 0 0 1 1 1 2 0 0 1 1\00"
@p94 = private constant [3 x i8] c"49\00"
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
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p94, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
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
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p94, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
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
; flow -> Indexed
define internal ptr @vq_f17(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p24, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v0)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p36, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v3)
  %b0v6 = call ptr @vq_f38(ptr %b0v3, ptr %b0v5, ptr %b0v1)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p38, i32 2, i32 6, ptr %b0v7, i32 6, ptr %b0v0)
  %b0v9 = call ptr @vq_f39(ptr %b0v0, ptr %b0v8, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v9
}
; flow -> Int
@c18_1_0 = private constant [2 x i8] c"0\00"
define internal ptr @vq_f18(i32 %b0v0, ptr %b0v1) {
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
  %b1v0 = call ptr @vastitas_int_decimal_v1(ptr @c18_1_0)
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
define internal i32 @vq_f19(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Int, Int)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p7, i32 1, i32 6, ptr %b0v0)
  %b0v4 = call ptr @vastitas_int_pair_first_v1(ptr %b0v3)
  %b0v5 = call i32 @vastitas_int_eq_v1(ptr %b0v4, ptr %b0v1)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p7, i32 1, i32 6, ptr %b0v0)
  %b0v7 = call ptr @vastitas_int_pair_second_v1(ptr %b0v6)
  %b0v8 = call i32 @vastitas_int_eq_v1(ptr %b0v7, ptr %b0v2)
  %b0v9 = and i32 %b0v5, %b0v8
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret i32 %b0v9
}
; flow -> Bool
@c20_0_8 = private constant [2 x i8] c"1\00"
@c20_0_17 = private constant [2 x i8] c"1\00"
define internal i32 @vq_f20(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Int, Int)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p8, i32 1, i32 6, ptr %b0v0)
  %b0v4 = call ptr @vastitas_int_pair_first_v1(ptr %b0v3)
  %b0v5 = call i32 @vastitas_int_eq_v1(ptr %b0v4, ptr %b0v1)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p8, i32 1, i32 6, ptr %b0v0)
  %b0v7 = call ptr @vastitas_int_pair_second_v1(ptr %b0v6)
  %b0v8 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_8)
  %b0v9 = call i32 @vastitas_int_eq_v1(ptr %b0v7, ptr %b0v8)
  %b0v10 = and i32 %b0v5, %b0v9
  %b0v11 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p9, i32 1, i32 6, ptr %b0v0)
  %b0v12 = call ptr @vastitas_int_pair_first_v1(ptr %b0v11)
  %b0v13 = call i32 @vastitas_int_eq_v1(ptr %b0v12, ptr %b0v2)
  %b0v14 = and i32 %b0v10, %b0v13
  %b0v15 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p9, i32 1, i32 6, ptr %b0v0)
  %b0v16 = call ptr @vastitas_int_pair_second_v1(ptr %b0v15)
  %b0v17 = call ptr @vastitas_int_decimal_v1(ptr @c20_0_17)
  %b0v18 = call i32 @vastitas_int_eq_v1(ptr %b0v16, ptr %b0v17)
  %b0v19 = and i32 %b0v14, %b0v18
  call void @vastitas_release_v1(ptr %b0v17)
  call void @vastitas_release_v1(ptr %b0v16)
  call void @vastitas_release_v1(ptr %b0v15)
  call void @vastitas_release_v1(ptr %b0v12)
  call void @vastitas_release_v1(ptr %b0v11)
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret i32 %b0v19
}
; flow -> Bool
@c21_0_8 = private constant [2 x i8] c"1\00"
@c21_0_17 = private constant [2 x i8] c"1\00"
define internal i32 @vq_f21(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Int, Int)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p10, i32 1, i32 6, ptr %b0v0)
  %b0v4 = call ptr @vastitas_int_pair_first_v1(ptr %b0v3)
  %b0v5 = call i32 @vastitas_int_eq_v1(ptr %b0v4, ptr %b0v1)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p10, i32 1, i32 6, ptr %b0v0)
  %b0v7 = call ptr @vastitas_int_pair_second_v1(ptr %b0v6)
  %b0v8 = call ptr @vastitas_int_decimal_v1(ptr @c21_0_8)
  %b0v9 = call i32 @vastitas_int_eq_v1(ptr %b0v7, ptr %b0v8)
  %b0v10 = and i32 %b0v5, %b0v9
  %b0v11 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p11, i32 1, i32 6, ptr %b0v0)
  %b0v12 = call ptr @vastitas_int_pair_first_v1(ptr %b0v11)
  %b0v13 = call i32 @vastitas_int_eq_v1(ptr %b0v12, ptr %b0v2)
  %b0v14 = and i32 %b0v10, %b0v13
  %b0v15 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p11, i32 1, i32 6, ptr %b0v0)
  %b0v16 = call ptr @vastitas_int_pair_second_v1(ptr %b0v15)
  %b0v17 = call ptr @vastitas_int_decimal_v1(ptr @c21_0_17)
  %b0v18 = call i32 @vastitas_int_eq_v1(ptr %b0v16, ptr %b0v17)
  %b0v19 = and i32 %b0v14, %b0v18
  call void @vastitas_release_v1(ptr %b0v17)
  call void @vastitas_release_v1(ptr %b0v16)
  call void @vastitas_release_v1(ptr %b0v15)
  call void @vastitas_release_v1(ptr %b0v12)
  call void @vastitas_release_v1(ptr %b0v11)
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret i32 %b0v19
}
; flow -> Indexed
@c22_0_3 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f22(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p40, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_decimal_v1(ptr @c22_0_3)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p42, i32 2, i32 6, ptr %b0v2, i32 0, ptr %b0v3)
  %b0v5 = call ptr @vq_f40(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 1, i32 6, ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v6
}
; flow -> Indexed
@c23_0_3 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f23(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p43, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_decimal_v1(ptr @c23_0_3)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p45, i32 2, i32 6, ptr %b0v2, i32 0, ptr %b0v3)
  %b0v5 = call ptr @vq_f41(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p34, i32 1, i32 6, ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v6
}
; flow -> Indexed
@c24_0_3 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f24(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p46, i32 2, i32 6, ptr %b0v0, i32 6, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_decimal_v1(ptr @c24_0_3)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p48, i32 2, i32 6, ptr %b0v2, i32 0, ptr %b0v3)
  %b0v5 = call ptr @vq_f42(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p35, i32 1, i32 6, ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v6
}
; flow -> Int
@c25_0_0 = private constant [2 x i8] c"3\00"
@c25_0_2 = private constant [3 x i8] c"18\00"
@c25_0_4 = private constant [2 x i8] c"1\00"
@c25_0_10 = private constant [3 x i8] c"17\00"
@c25_0_12 = private constant [2 x i8] c"1\00"
@c25_0_20 = private constant [2 x i8] c"2\00"
@c25_0_23 = private constant [2 x i8] c"8\00"
@c25_0_25 = private constant [2 x i8] c"1\00"
@c25_0_33 = private constant [2 x i8] c"0\00"
@c25_0_34 = private constant [2 x i8] c"0\00"
@c25_0_36 = private constant [2 x i8] c"1\00"
@c25_0_37 = private constant [2 x i8] c"2\00"
@c25_0_41 = private constant [2 x i8] c"1\00"
@c25_0_44 = private constant [2 x i8] c"5\00"
@c25_0_45 = private constant [3 x i8] c"-7\00"
@c25_0_47 = private constant [3 x i8] c"12\00"
@c25_0_48 = private constant [2 x i8] c"1\00"
@c25_0_50 = private constant [2 x i8] c"1\00"
@c25_0_58 = private constant [2 x i8] c"2\00"
@c25_0_65 = private constant [2 x i8] c"3\00"
@c25_0_72 = private constant [2 x i8] c"4\00"
@c25_0_77 = private constant [2 x i8] c"5\00"
@c25_0_81 = private constant [2 x i8] c"6\00"
@c25_0_84 = private constant [3 x i8] c"18\00"
@c25_0_88 = private constant [2 x i8] c"7\00"
@c25_0_93 = private constant [2 x i8] c"8\00"
@c25_0_98 = private constant [2 x i8] c"9\00"
@c25_0_106 = private constant [3 x i8] c"10\00"
@c25_0_109 = private constant [2 x i8] c"0\00"
@c25_0_110 = private constant [2 x i8] c"0\00"
@c25_0_112 = private constant [3 x i8] c"11\00"
@c25_0_122 = private constant [3 x i8] c"12\00"
@c25_0_136 = private constant [3 x i8] c"13\00"
@c25_0_139 = private constant [3 x i8] c"16\00"
@c25_0_141 = private constant [2 x i8] c"1\00"
@c25_0_148 = private constant [3 x i8] c"14\00"
@c25_0_151 = private constant [4 x i8] c"324\00"
@c25_0_153 = private constant [2 x i8] c"1\00"
@c25_0_156 = private constant [4 x i8] c"432\00"
@c25_0_157 = private constant [2 x i8] c"1\00"
@c25_0_159 = private constant [3 x i8] c"25\00"
@c25_0_162 = private constant [2 x i8] c"5\00"
@c25_0_163 = private constant [2 x i8] c"7\00"
@c25_0_168 = private constant [2 x i8] c"5\00"
@c25_0_169 = private constant [2 x i8] c"7\00"
@c25_0_172 = private constant [3 x i8] c"15\00"
@c25_0_175 = private constant [2 x i8] c"1\00"
@c25_0_176 = private constant [2 x i8] c"0\00"
@c25_0_183 = private constant [2 x i8] c"1\00"
@c25_0_184 = private constant [2 x i8] c"1\00"
@c25_0_187 = private constant [3 x i8] c"16\00"
@c25_0_190 = private constant [2 x i8] c"1\00"
@c25_0_191 = private constant [2 x i8] c"0\00"
@c25_0_198 = private constant [2 x i8] c"2\00"
@c25_0_199 = private constant [2 x i8] c"1\00"
@c25_0_202 = private constant [3 x i8] c"17\00"
@c25_0_205 = private constant [2 x i8] c"2\00"
@c25_0_206 = private constant [2 x i8] c"1\00"
@c25_0_208 = private constant [3 x i8] c"18\00"
@c25_0_213 = private constant [2 x i8] c"2\00"
@c25_0_214 = private constant [2 x i8] c"1\00"
@c25_0_216 = private constant [3 x i8] c"19\00"
@c25_0_221 = private constant [2 x i8] c"1\00"
@c25_0_222 = private constant [2 x i8] c"0\00"
@c25_0_224 = private constant [3 x i8] c"20\00"
@c25_0_229 = private constant [2 x i8] c"2\00"
@c25_0_230 = private constant [3 x i8] c"-1\00"
@c25_0_232 = private constant [3 x i8] c"21\00"
@c25_0_241 = private constant [3 x i8] c"22\00"
@c25_0_251 = private constant [3 x i8] c"23\00"
@c25_0_258 = private constant [2 x i8] c"2\00"
@c25_0_264 = private constant [2 x i8] c"1\00"
@c25_0_267 = private constant [3 x i8] c"24\00"
@c25_1_2 = private constant [2 x i8] c"0\00"
@c25_2_0 = private constant [2 x i8] c"0\00"
@c25_3_0 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f25() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_0)
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 1, i32 0, ptr %b0v0)
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_2)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 1, i32 0, ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_4)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v3, i32 0, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p24, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v7)
  %b0v9 = call ptr @vq_f17(ptr %b0v1, ptr %b0v5)
  %b0v10 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_10)
  %b0v11 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 1, i32 0, ptr %b0v10)
  %b0v12 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_12)
  %b0v13 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v11, i32 0, ptr %b0v12)
  %b0v14 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v15 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p49, i32 2, i32 6, ptr %b0v14, i32 6, ptr %b0v1)
  %b0v16 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v17 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p49, i32 2, i32 6, ptr %b0v16, i32 6, ptr %b0v15)
  %b0v18 = call ptr @vq_f43(ptr %b0v1, ptr %b0v15, ptr %b0v17, ptr %b0v13)
  %b0v19 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v20 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_20)
  %b0v21 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 1, i32 0, ptr %b0v20)
  %b0v22 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p24, i32 2, i32 6, ptr %b0v19, i32 6, ptr %b0v21)
  %b0v23 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_23)
  %b0v24 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 1, i32 0, ptr %b0v23)
  %b0v25 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_25)
  %b0v26 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v24, i32 0, ptr %b0v25)
  %b0v27 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v28 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p52, i32 2, i32 6, ptr %b0v27, i32 6, ptr %b0v22)
  %b0v29 = call ptr @vq_f44(ptr %b0v22, ptr %b0v28, ptr %b0v26)
  %b0v30 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v31 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p54, i32 2, i32 6, ptr %b0v30, i32 6, ptr %b0v1)
  %b0v32 = call ptr @vq_f45(ptr %b0v1, ptr %b0v31, ptr %b0v29)
  %b0v33 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_33)
  %b0v34 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_34)
  %b0v35 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p28, i32 2, i32 0, ptr %b0v33, i32 0, ptr %b0v34)
  %b0v36 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_36)
  %b0v37 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_37)
  %b0v38 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p28, i32 2, i32 0, ptr %b0v36, i32 0, ptr %b0v37)
  %b0v39 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v40 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p56, i32 2, i32 6, ptr %b0v39, i32 6, ptr %b0v38)
  %b0v41 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_41)
  %b0v42 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p58, i32 2, i32 6, ptr %b0v40, i32 0, ptr %b0v41)
  %b0v43 = call ptr @vq_f46(ptr %b0v38, ptr %b0v40, ptr %b0v42)
  %b0v44 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_44)
  %b0v45 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_45)
  %b0v46 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 3, i32 6, ptr %b0v38, i32 0, ptr %b0v44, i32 0, ptr %b0v45)
  %b0v47 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_47)
  %b0v48 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_48)
  %b0v49 = call i32 @vq_f19(ptr %b0v9, ptr %b0v47, ptr %b0v48)
  %b0v50 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_50)
  %b0v51 = call ptr @vq_f18(i32 %b0v49, ptr %b0v50)
  %b0v52 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v53 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p59, i32 2, i32 6, ptr %b0v52, i32 6, ptr %b0v1)
  %b0v54 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v55 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p59, i32 2, i32 6, ptr %b0v54, i32 6, ptr %b0v53)
  %b0v56 = call ptr @vq_f47(ptr %b0v1, ptr %b0v53, ptr %b0v55, ptr %b0v5)
  %b0v57 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p30, i32 2, i32 6, ptr %b0v9, i32 6, ptr %b0v56)
  %b0v58 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_58)
  %b0v59 = call ptr @vq_f18(i32 %b0v57, ptr %b0v58)
  %b0v60 = call ptr @vastitas_int_add_v1(ptr %b0v51, ptr %b0v59)
  %b0v61 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p26, i32 1, i32 6, ptr %b0v8)
  %b0v62 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p62, i32 2, i32 6, ptr %b0v61, i32 6, ptr %b0v1)
  %b0v63 = call ptr @vq_f48(ptr %b0v61, ptr %b0v1, ptr %b0v62, ptr %b0v5)
  %b0v64 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p30, i32 2, i32 6, ptr %b0v9, i32 6, ptr %b0v63)
  %b0v65 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_65)
  %b0v66 = call ptr @vq_f18(i32 %b0v64, ptr %b0v65)
  %b0v67 = call ptr @vastitas_int_add_v1(ptr %b0v60, ptr %b0v66)
  %b0v68 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 0)
  %b0v69 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p64, i32 2, i32 6, ptr %b0v68, i32 6, ptr %b0v1)
  %b0v70 = call ptr @vq_f49(ptr %b0v1, ptr %b0v69, ptr %b0v5)
  %b0v71 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p30, i32 2, i32 6, ptr %b0v9, i32 6, ptr %b0v70)
  %b0v72 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_72)
  %b0v73 = call ptr @vq_f18(i32 %b0v71, ptr %b0v72)
  %b0v74 = call ptr @vastitas_int_add_v1(ptr %b0v67, ptr %b0v73)
  %b0v75 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 0)
  %b0v76 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p25, i32 2, i32 6, ptr %b0v8, i32 6, ptr %b0v75)
  %b0v77 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_77)
  %b0v78 = call ptr @vq_f18(i32 %b0v76, ptr %b0v77)
  %b0v79 = call ptr @vastitas_int_add_v1(ptr %b0v74, ptr %b0v78)
  %b0v80 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p29, i32 2, i32 6, ptr %b0v9, i32 6, ptr %b0v1)
  %b0v81 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_81)
  %b0v82 = call ptr @vq_f18(i32 %b0v80, ptr %b0v81)
  %b0v83 = call ptr @vastitas_int_add_v1(ptr %b0v79, ptr %b0v82)
  %b0v84 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_84)
  %b0v85 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 1, i32 0, ptr %b0v84)
  %b0v86 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p29, i32 2, i32 6, ptr %b0v9, i32 6, ptr %b0v85)
  %b0v87 = xor i32 %b0v86, 1
  %b0v88 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_88)
  %b0v89 = call ptr @vq_f18(i32 %b0v87, ptr %b0v88)
  %b0v90 = call ptr @vastitas_int_add_v1(ptr %b0v83, ptr %b0v89)
  %b0v91 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p29, i32 2, i32 6, ptr %b0v18, i32 6, ptr %b0v1)
  %b0v92 = xor i32 %b0v91, 1
  %b0v93 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_93)
  %b0v94 = call ptr @vq_f18(i32 %b0v92, ptr %b0v93)
  %b0v95 = call ptr @vastitas_int_add_v1(ptr %b0v90, ptr %b0v94)
  %b0v96 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p29, i32 2, i32 6, ptr %b0v32, i32 6, ptr %b0v1)
  %b0v97 = xor i32 %b0v96, 1
  %b0v98 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_98)
  %b0v99 = call ptr @vq_f18(i32 %b0v97, ptr %b0v98)
  %b0v100 = call ptr @vastitas_int_add_v1(ptr %b0v95, ptr %b0v99)
  %b0v101 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 0)
  %b0v102 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p66, i32 2, i32 6, ptr %b0v101, i32 6, ptr %b0v1)
  %b0v103 = call ptr @vq_f50(ptr %b0v1, ptr %b0v102, ptr %b0v32)
  %b0v104 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p29, i32 2, i32 6, ptr %b0v103, i32 6, ptr %b0v1)
  %b0v105 = xor i32 %b0v104, 1
  %b0v106 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_106)
  %b0v107 = call ptr @vq_f18(i32 %b0v105, ptr %b0v106)
  %b0v108 = call ptr @vastitas_int_add_v1(ptr %b0v100, ptr %b0v107)
  %b0v109 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_109)
  %b0v110 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_110)
  %b0v111 = call i32 @vq_f19(ptr %b0v18, ptr %b0v109, ptr %b0v110)
  %b0v112 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_112)
  %b0v113 = call ptr @vq_f18(i32 %b0v111, ptr %b0v112)
  %b0v114 = call ptr @vastitas_int_add_v1(ptr %b0v108, ptr %b0v113)
  %b0v115 = call ptr @vq_f51(ptr %b0v1, ptr %b0v5)
  %b0v116 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v117 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p71, i32 2, i32 6, ptr %b0v116, i32 6, ptr %b0v1)
  %b0v118 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v119 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p71, i32 2, i32 6, ptr %b0v118, i32 6, ptr %b0v117)
  %b0v120 = call ptr @vq_f52(ptr %b0v1, ptr %b0v117, ptr %b0v119, ptr %b0v5)
  %b0v121 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p30, i32 2, i32 6, ptr %b0v115, i32 6, ptr %b0v120)
  %b0v122 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_122)
  %b0v123 = call ptr @vq_f18(i32 %b0v121, ptr %b0v122)
  %b0v124 = call ptr @vastitas_int_add_v1(ptr %b0v114, ptr %b0v123)
  %b0v125 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v126 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p74, i32 2, i32 6, ptr %b0v125, i32 6, ptr %b0v1)
  %b0v127 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v128 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p74, i32 2, i32 6, ptr %b0v127, i32 6, ptr %b0v126)
  %b0v129 = call ptr @vq_f53(ptr %b0v1, ptr %b0v126, ptr %b0v128, ptr %b0v5)
  %b0v130 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v131 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p77, i32 2, i32 6, ptr %b0v130, i32 6, ptr %b0v1)
  %b0v132 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v133 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p77, i32 2, i32 6, ptr %b0v132, i32 6, ptr %b0v131)
  %b0v134 = call ptr @vq_f54(ptr %b0v1, ptr %b0v131, ptr %b0v133, ptr %b0v5)
  %b0v135 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p30, i32 2, i32 6, ptr %b0v129, i32 6, ptr %b0v134)
  %b0v136 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_136)
  %b0v137 = call ptr @vq_f18(i32 %b0v135, ptr %b0v136)
  %b0v138 = call ptr @vastitas_int_add_v1(ptr %b0v124, ptr %b0v137)
  %b0v139 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_139)
  %b0v140 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 1, i32 0, ptr %b0v139)
  %b0v141 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_141)
  %b0v142 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v140, i32 0, ptr %b0v141)
  %b0v143 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 0)
  %b0v144 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p80, i32 2, i32 6, ptr %b0v143, i32 6, ptr %b0v1)
  %b0v145 = call ptr @vq_f55(ptr %b0v1, ptr %b0v144, ptr %b0v142)
  %b0v146 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p29, i32 2, i32 6, ptr %b0v145, i32 6, ptr %b0v1)
  %b0v147 = xor i32 %b0v146, 1
  %b0v148 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_148)
  %b0v149 = call ptr @vq_f18(i32 %b0v147, ptr %b0v148)
  %b0v150 = call ptr @vastitas_int_add_v1(ptr %b0v138, ptr %b0v149)
  %b0v151 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_151)
  %b0v152 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 1, i32 0, ptr %b0v151)
  %b0v153 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_153)
  %b0v154 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 2, i32 6, ptr %b0v152, i32 0, ptr %b0v153)
  %b0v155 = call ptr @vq_f56(ptr %b0v1, ptr %b0v154)
  %b0v156 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_156)
  %b0v157 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_157)
  %b0v158 = call i32 @vq_f19(ptr %b0v155, ptr %b0v156, ptr %b0v157)
  %b0v159 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_159)
  %b0v160 = call ptr @vq_f18(i32 %b0v158, ptr %b0v159)
  %b0v161 = call ptr @vastitas_int_add_v1(ptr %b0v150, ptr %b0v160)
  %b0v162 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_162)
  %b0v163 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_163)
  %b0v164 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 3, i32 6, ptr %b0v38, i32 0, ptr %b0v162, i32 0, ptr %b0v163)
  %b0v165 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 0)
  %b0v166 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p86, i32 2, i32 6, ptr %b0v165, i32 6, ptr %b0v38)
  %b0v167 = call ptr @vq_f57(ptr %b0v38, ptr %b0v166, ptr %b0v164)
  %b0v168 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_168)
  %b0v169 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_169)
  %b0v170 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 3, i32 6, ptr %b0v38, i32 0, ptr %b0v168, i32 0, ptr %b0v169)
  %b0v171 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p30, i32 2, i32 6, ptr %b0v167, i32 6, ptr %b0v170)
  %b0v172 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_172)
  %b0v173 = call ptr @vq_f18(i32 %b0v171, ptr %b0v172)
  %b0v174 = call ptr @vastitas_int_add_v1(ptr %b0v161, ptr %b0v173)
  %b0v175 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_175)
  %b0v176 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_176)
  %b0v177 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 3, i32 6, ptr %b0v35, i32 0, ptr %b0v175, i32 0, ptr %b0v176)
  %b0v178 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p18, i32 0)
  %b0v179 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p88, i32 2, i32 6, ptr %b0v178, i32 6, ptr %b0v35)
  %b0v180 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 0)
  %b0v181 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p88, i32 2, i32 6, ptr %b0v180, i32 6, ptr %b0v179)
  %b0v182 = call ptr @vq_f58(ptr %b0v35, ptr %b0v179, ptr %b0v181, ptr %b0v177)
  %b0v183 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_183)
  %b0v184 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_184)
  %b0v185 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 3, i32 6, ptr %b0v35, i32 0, ptr %b0v183, i32 0, ptr %b0v184)
  %b0v186 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p30, i32 2, i32 6, ptr %b0v182, i32 6, ptr %b0v185)
  %b0v187 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_187)
  %b0v188 = call ptr @vq_f18(i32 %b0v186, ptr %b0v187)
  %b0v189 = call ptr @vastitas_int_add_v1(ptr %b0v174, ptr %b0v188)
  %b0v190 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_190)
  %b0v191 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_191)
  %b0v192 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 3, i32 6, ptr %b0v35, i32 0, ptr %b0v190, i32 0, ptr %b0v191)
  %b0v193 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p19, i32 0)
  %b0v194 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p91, i32 2, i32 6, ptr %b0v193, i32 6, ptr %b0v35)
  %b0v195 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p18, i32 0)
  %b0v196 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p91, i32 2, i32 6, ptr %b0v195, i32 6, ptr %b0v194)
  %b0v197 = call ptr @vq_f59(ptr %b0v35, ptr %b0v194, ptr %b0v196, ptr %b0v192)
  %b0v198 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_198)
  %b0v199 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_199)
  %b0v200 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 3, i32 6, ptr %b0v35, i32 0, ptr %b0v198, i32 0, ptr %b0v199)
  %b0v201 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p30, i32 2, i32 6, ptr %b0v197, i32 6, ptr %b0v200)
  %b0v202 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_202)
  %b0v203 = call ptr @vq_f18(i32 %b0v201, ptr %b0v202)
  %b0v204 = call ptr @vastitas_int_add_v1(ptr %b0v189, ptr %b0v203)
  %b0v205 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_205)
  %b0v206 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_206)
  %b0v207 = call i32 @vq_f20(ptr %b0v43, ptr %b0v205, ptr %b0v206)
  %b0v208 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_208)
  %b0v209 = call ptr @vq_f18(i32 %b0v207, ptr %b0v208)
  %b0v210 = call ptr @vastitas_int_add_v1(ptr %b0v204, ptr %b0v209)
  %b0v211 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v212 = call ptr @vq_f22(ptr %b0v211, ptr %b0v38)
  %b0v213 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_213)
  %b0v214 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_214)
  %b0v215 = call i32 @vq_f21(ptr %b0v212, ptr %b0v213, ptr %b0v214)
  %b0v216 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_216)
  %b0v217 = call ptr @vq_f18(i32 %b0v215, ptr %b0v216)
  %b0v218 = call ptr @vastitas_int_add_v1(ptr %b0v210, ptr %b0v217)
  %b0v219 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v220 = call ptr @vq_f23(ptr %b0v219, ptr %b0v38)
  %b0v221 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_221)
  %b0v222 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_222)
  %b0v223 = call i32 @vq_f21(ptr %b0v220, ptr %b0v221, ptr %b0v222)
  %b0v224 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_224)
  %b0v225 = call ptr @vq_f18(i32 %b0v223, ptr %b0v224)
  %b0v226 = call ptr @vastitas_int_add_v1(ptr %b0v218, ptr %b0v225)
  %b0v227 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v228 = call ptr @vq_f24(ptr %b0v227, ptr %b0v38)
  %b0v229 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_229)
  %b0v230 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_230)
  %b0v231 = call i32 @vq_f21(ptr %b0v228, ptr %b0v229, ptr %b0v230)
  %b0v232 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_232)
  %b0v233 = call ptr @vq_f18(i32 %b0v231, ptr %b0v232)
  %b0v234 = call ptr @vastitas_int_add_v1(ptr %b0v226, ptr %b0v233)
  %b0v235 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v236 = call ptr @vq_f22(ptr %b0v235, ptr %b0v38)
  %b0v237 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v238 = call ptr @vq_f23(ptr %b0v237, ptr %b0v38)
  %b0v239 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p31, i32 2, i32 6, ptr %b0v236, i32 6, ptr %b0v238)
  %b0v240 = xor i32 %b0v239, 1
  %b0v241 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_241)
  %b0v242 = call ptr @vq_f18(i32 %b0v240, ptr %b0v241)
  %b0v243 = call ptr @vastitas_int_add_v1(ptr %b0v234, ptr %b0v242)
  %b0v244 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p20, i32 1, i32 6, ptr %b0v46)
  %b0v245 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p22, i32 1, i32 6, ptr %b0v244)
  %b0v246 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p31, i32 2, i32 6, ptr %b0v245, i32 6, ptr %b0v46)
  %b0v247 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 1, i32 6, ptr %b0v46)
  %b0v248 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p23, i32 1, i32 6, ptr %b0v247)
  %b0v249 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p31, i32 2, i32 6, ptr %b0v248, i32 6, ptr %b0v46)
  %b0v250 = and i32 %b0v246, %b0v249
  %b0v251 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_251)
  %b0v252 = call ptr @vq_f18(i32 %b0v250, ptr %b0v251)
  %b0v253 = call ptr @vastitas_int_add_v1(ptr %b0v243, ptr %b0v252)
  %b0v254 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v255 = call ptr @vq_f23(ptr %b0v254, ptr %b0v38)
  %b0v256 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p32, i32 2, i32 6, ptr %b0v43, i32 6, ptr %b0v255)
  %b0v257 = call ptr @vastitas_int_pair_first_v1(ptr %b0v256)
  %b0v258 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_258)
  %b0v259 = call i32 @vastitas_int_eq_v1(ptr %b0v257, ptr %b0v258)
  %b0v260 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v261 = call ptr @vq_f23(ptr %b0v260, ptr %b0v38)
  %b0v262 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p32, i32 2, i32 6, ptr %b0v43, i32 6, ptr %b0v261)
  %b0v263 = call ptr @vastitas_int_pair_second_v1(ptr %b0v262)
  %b0v264 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_264)
  %b0v265 = call i32 @vastitas_int_eq_v1(ptr %b0v263, ptr %b0v264)
  %b0v266 = and i32 %b0v259, %b0v265
  %b0v267 = call ptr @vastitas_int_decimal_v1(ptr @c25_0_267)
  %b0v268 = call ptr @vq_f18(i32 %b0v266, ptr %b0v267)
  %b0v269 = call ptr @vastitas_int_add_v1(ptr %b0v253, ptr %b0v268)
  br label %e0_1
e0_1:
  call void @vastitas_retain_v1(ptr %b0v269)
  call void @vastitas_release_v1(ptr %b0v268)
  call void @vastitas_release_v1(ptr %b0v267)
  call void @vastitas_release_v1(ptr %b0v264)
  call void @vastitas_release_v1(ptr %b0v263)
  call void @vastitas_release_v1(ptr %b0v262)
  call void @vastitas_release_v1(ptr %b0v261)
  call void @vastitas_release_v1(ptr %b0v260)
  call void @vastitas_release_v1(ptr %b0v258)
  call void @vastitas_release_v1(ptr %b0v257)
  call void @vastitas_release_v1(ptr %b0v256)
  call void @vastitas_release_v1(ptr %b0v255)
  call void @vastitas_release_v1(ptr %b0v254)
  call void @vastitas_release_v1(ptr %b0v253)
  call void @vastitas_release_v1(ptr %b0v252)
  call void @vastitas_release_v1(ptr %b0v251)
  call void @vastitas_release_v1(ptr %b0v248)
  call void @vastitas_release_v1(ptr %b0v247)
  call void @vastitas_release_v1(ptr %b0v245)
  call void @vastitas_release_v1(ptr %b0v244)
  call void @vastitas_release_v1(ptr %b0v243)
  call void @vastitas_release_v1(ptr %b0v242)
  call void @vastitas_release_v1(ptr %b0v241)
  call void @vastitas_release_v1(ptr %b0v238)
  call void @vastitas_release_v1(ptr %b0v237)
  call void @vastitas_release_v1(ptr %b0v236)
  call void @vastitas_release_v1(ptr %b0v235)
  call void @vastitas_release_v1(ptr %b0v234)
  call void @vastitas_release_v1(ptr %b0v233)
  call void @vastitas_release_v1(ptr %b0v232)
  call void @vastitas_release_v1(ptr %b0v230)
  call void @vastitas_release_v1(ptr %b0v229)
  call void @vastitas_release_v1(ptr %b0v228)
  call void @vastitas_release_v1(ptr %b0v227)
  call void @vastitas_release_v1(ptr %b0v226)
  call void @vastitas_release_v1(ptr %b0v225)
  call void @vastitas_release_v1(ptr %b0v224)
  call void @vastitas_release_v1(ptr %b0v222)
  call void @vastitas_release_v1(ptr %b0v221)
  call void @vastitas_release_v1(ptr %b0v220)
  call void @vastitas_release_v1(ptr %b0v219)
  call void @vastitas_release_v1(ptr %b0v218)
  call void @vastitas_release_v1(ptr %b0v217)
  call void @vastitas_release_v1(ptr %b0v216)
  call void @vastitas_release_v1(ptr %b0v214)
  call void @vastitas_release_v1(ptr %b0v213)
  call void @vastitas_release_v1(ptr %b0v212)
  call void @vastitas_release_v1(ptr %b0v211)
  call void @vastitas_release_v1(ptr %b0v210)
  call void @vastitas_release_v1(ptr %b0v209)
  call void @vastitas_release_v1(ptr %b0v208)
  call void @vastitas_release_v1(ptr %b0v206)
  call void @vastitas_release_v1(ptr %b0v205)
  call void @vastitas_release_v1(ptr %b0v204)
  call void @vastitas_release_v1(ptr %b0v203)
  call void @vastitas_release_v1(ptr %b0v202)
  call void @vastitas_release_v1(ptr %b0v200)
  call void @vastitas_release_v1(ptr %b0v199)
  call void @vastitas_release_v1(ptr %b0v198)
  call void @vastitas_release_v1(ptr %b0v197)
  call void @vastitas_release_v1(ptr %b0v196)
  call void @vastitas_release_v1(ptr %b0v195)
  call void @vastitas_release_v1(ptr %b0v194)
  call void @vastitas_release_v1(ptr %b0v193)
  call void @vastitas_release_v1(ptr %b0v192)
  call void @vastitas_release_v1(ptr %b0v191)
  call void @vastitas_release_v1(ptr %b0v190)
  call void @vastitas_release_v1(ptr %b0v189)
  call void @vastitas_release_v1(ptr %b0v188)
  call void @vastitas_release_v1(ptr %b0v187)
  call void @vastitas_release_v1(ptr %b0v185)
  call void @vastitas_release_v1(ptr %b0v184)
  call void @vastitas_release_v1(ptr %b0v183)
  call void @vastitas_release_v1(ptr %b0v182)
  call void @vastitas_release_v1(ptr %b0v181)
  call void @vastitas_release_v1(ptr %b0v180)
  call void @vastitas_release_v1(ptr %b0v179)
  call void @vastitas_release_v1(ptr %b0v178)
  call void @vastitas_release_v1(ptr %b0v177)
  call void @vastitas_release_v1(ptr %b0v176)
  call void @vastitas_release_v1(ptr %b0v175)
  call void @vastitas_release_v1(ptr %b0v174)
  call void @vastitas_release_v1(ptr %b0v173)
  call void @vastitas_release_v1(ptr %b0v172)
  call void @vastitas_release_v1(ptr %b0v170)
  call void @vastitas_release_v1(ptr %b0v169)
  call void @vastitas_release_v1(ptr %b0v168)
  call void @vastitas_release_v1(ptr %b0v167)
  call void @vastitas_release_v1(ptr %b0v166)
  call void @vastitas_release_v1(ptr %b0v165)
  call void @vastitas_release_v1(ptr %b0v164)
  call void @vastitas_release_v1(ptr %b0v163)
  call void @vastitas_release_v1(ptr %b0v162)
  call void @vastitas_release_v1(ptr %b0v161)
  call void @vastitas_release_v1(ptr %b0v160)
  call void @vastitas_release_v1(ptr %b0v159)
  call void @vastitas_release_v1(ptr %b0v157)
  call void @vastitas_release_v1(ptr %b0v156)
  call void @vastitas_release_v1(ptr %b0v155)
  call void @vastitas_release_v1(ptr %b0v154)
  call void @vastitas_release_v1(ptr %b0v153)
  call void @vastitas_release_v1(ptr %b0v152)
  call void @vastitas_release_v1(ptr %b0v151)
  call void @vastitas_release_v1(ptr %b0v150)
  call void @vastitas_release_v1(ptr %b0v149)
  call void @vastitas_release_v1(ptr %b0v148)
  call void @vastitas_release_v1(ptr %b0v145)
  call void @vastitas_release_v1(ptr %b0v144)
  call void @vastitas_release_v1(ptr %b0v143)
  call void @vastitas_release_v1(ptr %b0v142)
  call void @vastitas_release_v1(ptr %b0v141)
  call void @vastitas_release_v1(ptr %b0v140)
  call void @vastitas_release_v1(ptr %b0v139)
  call void @vastitas_release_v1(ptr %b0v138)
  call void @vastitas_release_v1(ptr %b0v137)
  call void @vastitas_release_v1(ptr %b0v136)
  call void @vastitas_release_v1(ptr %b0v134)
  call void @vastitas_release_v1(ptr %b0v133)
  call void @vastitas_release_v1(ptr %b0v132)
  call void @vastitas_release_v1(ptr %b0v131)
  call void @vastitas_release_v1(ptr %b0v130)
  call void @vastitas_release_v1(ptr %b0v129)
  call void @vastitas_release_v1(ptr %b0v128)
  call void @vastitas_release_v1(ptr %b0v127)
  call void @vastitas_release_v1(ptr %b0v126)
  call void @vastitas_release_v1(ptr %b0v125)
  call void @vastitas_release_v1(ptr %b0v124)
  call void @vastitas_release_v1(ptr %b0v123)
  call void @vastitas_release_v1(ptr %b0v122)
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
  call void @vastitas_release_v1(ptr %b0v103)
  call void @vastitas_release_v1(ptr %b0v102)
  call void @vastitas_release_v1(ptr %b0v101)
  call void @vastitas_release_v1(ptr %b0v100)
  call void @vastitas_release_v1(ptr %b0v99)
  call void @vastitas_release_v1(ptr %b0v98)
  call void @vastitas_release_v1(ptr %b0v95)
  call void @vastitas_release_v1(ptr %b0v94)
  call void @vastitas_release_v1(ptr %b0v93)
  call void @vastitas_release_v1(ptr %b0v90)
  call void @vastitas_release_v1(ptr %b0v89)
  call void @vastitas_release_v1(ptr %b0v88)
  call void @vastitas_release_v1(ptr %b0v85)
  call void @vastitas_release_v1(ptr %b0v84)
  call void @vastitas_release_v1(ptr %b0v83)
  call void @vastitas_release_v1(ptr %b0v82)
  call void @vastitas_release_v1(ptr %b0v81)
  call void @vastitas_release_v1(ptr %b0v79)
  call void @vastitas_release_v1(ptr %b0v78)
  call void @vastitas_release_v1(ptr %b0v77)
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
  call void @vastitas_release_v1(ptr %b0v63)
  call void @vastitas_release_v1(ptr %b0v62)
  call void @vastitas_release_v1(ptr %b0v61)
  call void @vastitas_release_v1(ptr %b0v60)
  call void @vastitas_release_v1(ptr %b0v59)
  call void @vastitas_release_v1(ptr %b0v58)
  call void @vastitas_release_v1(ptr %b0v56)
  call void @vastitas_release_v1(ptr %b0v55)
  call void @vastitas_release_v1(ptr %b0v54)
  call void @vastitas_release_v1(ptr %b0v53)
  call void @vastitas_release_v1(ptr %b0v52)
  call void @vastitas_release_v1(ptr %b0v51)
  call void @vastitas_release_v1(ptr %b0v50)
  call void @vastitas_release_v1(ptr %b0v48)
  call void @vastitas_release_v1(ptr %b0v47)
  call void @vastitas_release_v1(ptr %b0v46)
  call void @vastitas_release_v1(ptr %b0v45)
  call void @vastitas_release_v1(ptr %b0v44)
  call void @vastitas_release_v1(ptr %b0v43)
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
  call void @vastitas_release_v1(ptr %b0v32)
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
  %b1v0 = phi ptr [ %b0v269, %e0_1 ]
  %b1v1 = phi ptr [ %b0v269, %e0_1 ]
  call void @vastitas_print_v1(ptr @show1, i64 8, i32 0, ptr %b1v0, i32 0)
  %b1v2 = call ptr @vastitas_int_decimal_v1(ptr @c25_1_2)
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
  %b2v0 = call ptr @vastitas_int_decimal_v1(ptr @c25_2_0)
  br label %e2_4
e2_4:
  br label %b4
; block ()
b3:
  %b3v0 = call ptr @vastitas_int_decimal_v1(ptr @c25_3_0)
  br label %e3_4
e3_4:
  br label %b4
; block (Int)
b4:
  %b4v0 = phi ptr [ %b2v0, %e2_4 ], [ %b3v0, %e3_4 ]
  ret ptr %b4v0
}
; flow -> Pair<Nat>
define internal ptr @vq_f26(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vastitas_nat_pair_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Pair<Int>
define internal ptr @vq_f27(ptr %b0v0, ptr %b0v1) {
; block (Nat, Int)
b0:
  %b0v2 = call ptr @vastitas_nat_to_int_v1(ptr %b0v0)
  %b0v3 = call ptr @vastitas_int_pair_v1(ptr %b0v2, ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Pair<Int>
define internal ptr @vq_f28(ptr %b0v0, ptr %b0v1) {
; block (Int, Nat)
b0:
  %b0v2 = call ptr @vastitas_nat_to_int_v1(ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_v1(ptr %b0v0, ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Pair<Int>
define internal ptr @vq_f29(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vastitas_int_pair_v1(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Nat
define internal ptr @vq_f30(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vq_f9(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f31(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vq_f2(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f32(ptr %b0v0, ptr %b0v1) {
; block (Nat, Int)
b0:
  %b0v2 = call ptr @vq_f27(ptr %b0v0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v2)
  %b0v5 = call ptr @vq_f31(ptr %b0v3, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v5
}
; flow -> Int
define internal ptr @vq_f33(ptr %b0v0, ptr %b0v1) {
; block (Int, Nat)
b0:
  %b0v2 = call ptr @vq_f28(ptr %b0v0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v2)
  %b0v5 = call ptr @vq_f31(ptr %b0v3, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v5
}
; flow -> Nat
define internal ptr @vq_f34(ptr %b0v0, ptr %b0v1) {
; block (Nat, Nat)
b0:
  %b0v2 = call ptr @vq_f13(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f35(ptr %b0v0, ptr %b0v1) {
; block (Int, Int)
b0:
  %b0v2 = call ptr @vq_f8(ptr %b0v0, ptr %b0v1)
  ret ptr %b0v2
}
; flow -> Int
define internal ptr @vq_f36(ptr %b0v0, ptr %b0v1) {
; block (Nat, Int)
b0:
  %b0v2 = call ptr @vq_f27(ptr %b0v0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v2)
  %b0v5 = call ptr @vq_f35(ptr %b0v3, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v5
}
; flow -> Int
define internal ptr @vq_f37(ptr %b0v0, ptr %b0v1) {
; block (Int, Nat)
b0:
  %b0v2 = call ptr @vq_f28(ptr %b0v0, ptr %b0v1)
  %b0v3 = call ptr @vastitas_int_pair_first_v1(ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_pair_second_v1(ptr %b0v2)
  %b0v5 = call ptr @vq_f35(ptr %b0v3, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f38(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p37, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f39(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p39, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f40(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p41, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v3)
  ret ptr %b0v4
}
; flow -> Indexed
define internal ptr @vq_f41(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p44, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v3)
  ret ptr %b0v4
}
; flow -> Indexed
define internal ptr @vq_f42(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p47, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v3)
  ret ptr %b0v4
}
; flow -> Indexed
define internal ptr @vq_f43(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p51, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p50, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f44(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p53, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f45(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p55, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f46(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p57, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f47(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p61, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p60, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f48(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p63, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v3)
  ret ptr %b0v4
}
; flow -> Indexed
define internal ptr @vq_f49(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p65, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f50(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p67, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f51(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p68, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v0)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p68, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v3)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p70, i32 3, i32 6, ptr %b0v3, i32 6, ptr %b0v5, i32 6, ptr %b0v1)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p69, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v3, i32 6, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v7
}
; flow -> Indexed
define internal ptr @vq_f52(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p73, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p72, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f53(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p76, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p75, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f54(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p79, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p78, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f55(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p81, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f56(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p82, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v0)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p82, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v3)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 0)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p82, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v5)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p85, i32 3, i32 6, ptr %b0v5, i32 6, ptr %b0v7, i32 6, ptr %b0v1)
  %b0v9 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p84, i32 3, i32 6, ptr %b0v3, i32 6, ptr %b0v5, i32 6, ptr %b0v8)
  %b0v10 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p83, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v3, i32 6, ptr %b0v9)
  call void @vastitas_release_v1(ptr %b0v9)
  call void @vastitas_release_v1(ptr %b0v8)
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v10
}
; flow -> Indexed
define internal ptr @vq_f57(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p87, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f58(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p90, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p89, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f59(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p93, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p92, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f25()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  %final = call i32 @vastitas_output_finish_v1(i32 %status)
  ret i32 %final
}
