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
@p0 = private constant [3 x i8] c"20\00"
@p1 = private constant [3 x i8] c"20\00"
@p2 = private constant [3 x i8] c"20\00"
@p3 = private constant [5 x i8] c"24 0\00"
@p4 = private constant [5 x i8] c"24 0\00"
@p5 = private constant [5 x i8] c"24 1\00"
@p6 = private constant [29 x i8] c"14 1 0 2 1 1 1 1 1 1 1 2 1 1\00"
@p7 = private constant [31 x i8] c"14 2 0 1 2 2 2 0 1 1 2 0 1 1 1\00"
@p8 = private constant [19 x i8] c"14 1 0 1 1 1 2 2 1\00"
@p9 = private constant [19 x i8] c"14 1 0 1 1 1 2 1 1\00"
@p10 = private constant [33 x i8] c"14 2 0 2 1 2 1 0 1 1 1 2 0 1 1 1\00"
@p11 = private constant [19 x i8] c"14 1 0 1 1 1 1 1 1\00"
@p12 = private constant [43 x i8] c"14 2 0 2 2 2 1 0 1 1 2 0 1 1 1 1 2 0 1 1 1\00"
@p13 = private constant [43 x i8] c"14 2 0 2 1 2 1 0 1 1 2 2 1 0 1 1 2 0 1 1 1\00"
@p14 = private constant [3 x i8] c"15\00"
@p15 = private constant [3 x i8] c"18\00"
@p16 = private constant [3 x i8] c"17\00"
@p17 = private constant [3 x i8] c"17\00"
@p18 = private constant [3 x i8] c"21\00"
@p19 = private constant [3 x i8] c"22\00"
@p20 = private constant [3 x i8] c"21\00"
@p21 = private constant [3 x i8] c"22\00"
@p22 = private constant [3 x i8] c"23\00"
@p23 = private constant [3 x i8] c"19\00"
@p24 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p25 = private constant [3 x i8] c"19\00"
@p26 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p27 = private constant [3 x i8] c"19\00"
@p28 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p29 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p30 = private constant [3 x i8] c"19\00"
@p31 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p32 = private constant [3 x i8] c"19\00"
@p33 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p34 = private constant [3 x i8] c"19\00"
@p35 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p36 = private constant [3 x i8] c"20\00"
@p37 = private constant [3 x i8] c"19\00"
@p38 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p39 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p40 = private constant [3 x i8] c"19\00"
@p41 = private constant [3 x i8] c"25\00"
@p42 = private constant [3 x i8] c"19\00"
@p43 = private constant [19 x i8] c"48 1 1 1 1 1 1 4 1\00"
@p44 = private constant [3 x i8] c"19\00"
@p45 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p46 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p47 = private constant [3 x i8] c"19\00"
@p48 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p49 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p50 = private constant [3 x i8] c"19\00"
@p51 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p52 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p53 = private constant [3 x i8] c"19\00"
@p54 = private constant [29 x i8] c"48 2 1 2 1 1 0 1 1 1 1 1 2 1\00"
@p55 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 2 1 1 1 2 0 0 1 1\00"
@p56 = private constant [3 x i8] c"19\00"
@p57 = private constant [19 x i8] c"48 1 1 1 1 1 1 2 1\00"
@p58 = private constant [3 x i8] c"19\00"
@p59 = private constant [39 x i8] c"48 2 2 2 1 2 0 0 1 1 0 2 0 1 2 0 0 1 1\00"
@p60 = private constant [3 x i8] c"19\00"
@p61 = private constant [49 x i8] c"48 2 2 2 1 2 0 0 1 1 0 2 1 2 0 0 1 1 1 2 0 0 1 1\00"
@p62 = private constant [49 x i8] c"48 2 2 2 1 2 0 0 1 1 1 2 0 0 1 1 2 0 1 2 0 0 1 1\00"
@p63 = private constant [3 x i8] c"19\00"
@p64 = private constant [49 x i8] c"48 2 2 2 1 2 0 0 1 1 1 2 0 0 1 1 2 0 1 2 0 0 1 1\00"
@p65 = private constant [49 x i8] c"48 2 2 2 1 2 0 0 1 1 0 2 1 2 0 0 1 1 1 2 0 0 1 1\00"
@p66 = private constant [3 x i8] c"19\00"
@p67 = private constant [19 x i8] c"48 1 1 1 1 1 0 1 1\00"
@p68 = private constant [3 x i8] c"19\00"
@p69 = private constant [19 x i8] c"48 1 1 1 1 1 0 1 1\00"
declare ptr @vastitas_primitive_pair_v1(ptr, i32, ...)
declare ptr @vastitas_primitive_indexed_v1(ptr, i32, ...)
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
define internal i32 @vq_f1(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Int, Int)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p3, i32 1, i32 6, ptr %b0v0)
  %b0v4 = call ptr @vastitas_int_pair_first_v1(ptr %b0v3)
  %b0v5 = call i32 @vastitas_int_eq_v1(ptr %b0v4, ptr %b0v1)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p3, i32 1, i32 6, ptr %b0v0)
  %b0v7 = call ptr @vastitas_int_pair_second_v1(ptr %b0v6)
  %b0v8 = call i32 @vastitas_int_eq_v1(ptr %b0v7, ptr %b0v2)
  %b0v9 = and i32 %b0v5, %b0v8
  call void @vastitas_release_v1(ptr %b0v7)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  ret i32 %b0v9
}
; flow -> Indexed
@c2_0_1 = private constant [2 x i8] c"3\00"
@c2_0_4 = private constant [2 x i8] c"3\00"
define internal ptr @vq_f2(ptr %b0v0) {
; block (Indexed)
b0:
  %b0v1 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_1)
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 1, i32 0, ptr %b0v1)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v4 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_4)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 1, i32 0, ptr %b0v4)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v5)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p23, i32 2, i32 6, ptr %b0v7, i32 6, ptr %b0v6)
  %b0v9 = call ptr @vq_f4(ptr %b0v6, ptr %b0v8, ptr %b0v0)
  %b0v10 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v11 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p25, i32 2, i32 6, ptr %b0v10, i32 6, ptr %b0v2)
  %b0v12 = call ptr @vq_f5(ptr %b0v2, ptr %b0v11, ptr %b0v9)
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
  ret ptr %b0v12
}
; flow -> Int
@c3_0_0 = private constant [3 x i8] c"18\00"
@c3_0_2 = private constant [2 x i8] c"1\00"
@c3_0_7 = private constant [2 x i8] c"3\00"
@c3_0_9 = private constant [3 x i8] c"17\00"
@c3_0_11 = private constant [2 x i8] c"1\00"
@c3_0_19 = private constant [2 x i8] c"2\00"
@c3_0_22 = private constant [2 x i8] c"8\00"
@c3_0_24 = private constant [2 x i8] c"1\00"
@c3_0_32 = private constant [2 x i8] c"1\00"
@c3_0_33 = private constant [2 x i8] c"2\00"
@c3_0_37 = private constant [2 x i8] c"1\00"
@c3_0_40 = private constant [2 x i8] c"1\00"
@c3_0_41 = private constant [2 x i8] c"2\00"
@c3_0_43 = private constant [2 x i8] c"3\00"
@c3_0_44 = private constant [2 x i8] c"4\00"
@c3_0_47 = private constant [3 x i8] c"12\00"
@c3_0_48 = private constant [2 x i8] c"1\00"
@c3_0_50 = private constant [2 x i8] c"1\00"
@c3_0_59 = private constant [2 x i8] c"2\00"
@c3_0_67 = private constant [2 x i8] c"3\00"
@c3_0_75 = private constant [2 x i8] c"4\00"
@c3_0_80 = private constant [2 x i8] c"5\00"
@c3_0_85 = private constant [2 x i8] c"6\00"
@c3_0_90 = private constant [2 x i8] c"7\00"
@c3_0_93 = private constant [2 x i8] c"0\00"
@c3_0_94 = private constant [2 x i8] c"0\00"
@c3_0_96 = private constant [2 x i8] c"8\00"
@c3_0_101 = private constant [2 x i8] c"0\00"
@c3_0_102 = private constant [2 x i8] c"0\00"
@c3_0_105 = private constant [2 x i8] c"9\00"
@c3_0_115 = private constant [3 x i8] c"10\00"
@c3_0_129 = private constant [3 x i8] c"11\00"
@c3_0_132 = private constant [3 x i8] c"16\00"
@c3_0_134 = private constant [2 x i8] c"1\00"
@c3_0_141 = private constant [3 x i8] c"12\00"
@c3_0_144 = private constant [2 x i8] c"1\00"
@c3_0_145 = private constant [2 x i8] c"2\00"
@c3_0_147 = private constant [2 x i8] c"1\00"
@c3_0_148 = private constant [2 x i8] c"2\00"
@c3_0_150 = private constant [2 x i8] c"5\00"
@c3_0_151 = private constant [2 x i8] c"7\00"
@c3_0_156 = private constant [2 x i8] c"1\00"
@c3_0_157 = private constant [2 x i8] c"2\00"
@c3_0_159 = private constant [2 x i8] c"5\00"
@c3_0_160 = private constant [2 x i8] c"7\00"
@c3_0_163 = private constant [3 x i8] c"13\00"
@c3_0_166 = private constant [2 x i8] c"0\00"
@c3_0_167 = private constant [2 x i8] c"0\00"
@c3_0_169 = private constant [2 x i8] c"0\00"
@c3_0_170 = private constant [2 x i8] c"0\00"
@c3_0_172 = private constant [2 x i8] c"1\00"
@c3_0_173 = private constant [2 x i8] c"0\00"
@c3_0_180 = private constant [2 x i8] c"0\00"
@c3_0_181 = private constant [2 x i8] c"0\00"
@c3_0_183 = private constant [2 x i8] c"1\00"
@c3_0_184 = private constant [2 x i8] c"1\00"
@c3_0_187 = private constant [3 x i8] c"14\00"
@c3_0_190 = private constant [2 x i8] c"0\00"
@c3_0_191 = private constant [2 x i8] c"0\00"
@c3_0_193 = private constant [2 x i8] c"0\00"
@c3_0_194 = private constant [2 x i8] c"0\00"
@c3_0_196 = private constant [2 x i8] c"1\00"
@c3_0_197 = private constant [2 x i8] c"0\00"
@c3_0_204 = private constant [2 x i8] c"0\00"
@c3_0_205 = private constant [2 x i8] c"0\00"
@c3_0_207 = private constant [2 x i8] c"2\00"
@c3_0_208 = private constant [2 x i8] c"1\00"
@c3_0_211 = private constant [3 x i8] c"15\00"
@c3_0_216 = private constant [2 x i8] c"2\00"
@c3_0_220 = private constant [2 x i8] c"1\00"
@c3_0_223 = private constant [3 x i8] c"16\00"
@c3_0_228 = private constant [3 x i8] c"10\00"
@c3_0_232 = private constant [2 x i8] c"1\00"
@c3_0_235 = private constant [3 x i8] c"17\00"
@c3_0_238 = private constant [2 x i8] c"0\00"
@c3_0_239 = private constant [2 x i8] c"0\00"
@c3_0_241 = private constant [2 x i8] c"3\00"
@c3_0_242 = private constant [2 x i8] c"4\00"
@c3_0_246 = private constant [2 x i8] c"0\00"
@c3_0_248 = private constant [3 x i8] c"18\00"
@c3_0_251 = private constant [2 x i8] c"1\00"
@c3_0_252 = private constant [2 x i8] c"2\00"
@c3_0_255 = private constant [2 x i8] c"1\00"
@c3_0_256 = private constant [2 x i8] c"2\00"
@c3_0_258 = private constant [2 x i8] c"3\00"
@c3_0_259 = private constant [2 x i8] c"4\00"
@c3_0_263 = private constant [3 x i8] c"19\00"
@c3_0_272 = private constant [3 x i8] c"20\00"
@c3_0_280 = private constant [3 x i8] c"21\00"
@c3_1_2 = private constant [2 x i8] c"0\00"
@c3_2_0 = private constant [2 x i8] c"0\00"
@c3_3_0 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f3() {
; block ()
b0:
  %b0v0 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_0)
  %b0v1 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 1, i32 0, ptr %b0v0)
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_2)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v1, i32 0, ptr %b0v2)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v5)
  %b0v7 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_7)
  %b0v8 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 1, i32 0, ptr %b0v7)
  %b0v9 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_9)
  %b0v10 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 1, i32 0, ptr %b0v9)
  %b0v11 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_11)
  %b0v12 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v10, i32 0, ptr %b0v11)
  %b0v13 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v14 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 2, i32 6, ptr %b0v13, i32 6, ptr %b0v8)
  %b0v15 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v16 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p27, i32 2, i32 6, ptr %b0v15, i32 6, ptr %b0v14)
  %b0v17 = call ptr @vq_f6(ptr %b0v8, ptr %b0v14, ptr %b0v16, ptr %b0v12)
  %b0v18 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v19 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_19)
  %b0v20 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 1, i32 0, ptr %b0v19)
  %b0v21 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 2, i32 6, ptr %b0v18, i32 6, ptr %b0v20)
  %b0v22 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_22)
  %b0v23 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 1, i32 0, ptr %b0v22)
  %b0v24 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_24)
  %b0v25 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v23, i32 0, ptr %b0v24)
  %b0v26 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v27 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p30, i32 2, i32 6, ptr %b0v26, i32 6, ptr %b0v21)
  %b0v28 = call ptr @vq_f7(ptr %b0v21, ptr %b0v27, ptr %b0v25)
  %b0v29 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v30 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p32, i32 2, i32 6, ptr %b0v29, i32 6, ptr %b0v8)
  %b0v31 = call ptr @vq_f8(ptr %b0v8, ptr %b0v30, ptr %b0v28)
  %b0v32 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_32)
  %b0v33 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_33)
  %b0v34 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v32, i32 0, ptr %b0v33)
  %b0v35 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v36 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p34, i32 2, i32 6, ptr %b0v35, i32 6, ptr %b0v34)
  %b0v37 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_37)
  %b0v38 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p36, i32 2, i32 6, ptr %b0v36, i32 0, ptr %b0v37)
  %b0v39 = call ptr @vq_f9(ptr %b0v34, ptr %b0v36, ptr %b0v38)
  %b0v40 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_40)
  %b0v41 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_41)
  %b0v42 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v40, i32 0, ptr %b0v41)
  %b0v43 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_43)
  %b0v44 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_44)
  %b0v45 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 3, i32 6, ptr %b0v42, i32 0, ptr %b0v43, i32 0, ptr %b0v44)
  %b0v46 = call ptr @vq_f2(ptr %b0v3)
  %b0v47 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_47)
  %b0v48 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_48)
  %b0v49 = call i32 @vq_f1(ptr %b0v46, ptr %b0v47, ptr %b0v48)
  %b0v50 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_50)
  %b0v51 = call ptr @vq_f0(i32 %b0v49, ptr %b0v50)
  %b0v52 = call ptr @vq_f2(ptr %b0v3)
  %b0v53 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v54 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p37, i32 2, i32 6, ptr %b0v53, i32 6, ptr %b0v8)
  %b0v55 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v56 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p37, i32 2, i32 6, ptr %b0v55, i32 6, ptr %b0v54)
  %b0v57 = call ptr @vq_f10(ptr %b0v8, ptr %b0v54, ptr %b0v56, ptr %b0v3)
  %b0v58 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v52, i32 6, ptr %b0v57)
  %b0v59 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_59)
  %b0v60 = call ptr @vq_f0(i32 %b0v58, ptr %b0v59)
  %b0v61 = call ptr @vastitas_int_add_v1(ptr %b0v51, ptr %b0v60)
  %b0v62 = call ptr @vq_f2(ptr %b0v3)
  %b0v63 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 1, i32 6, ptr %b0v6)
  %b0v64 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p40, i32 2, i32 6, ptr %b0v63, i32 6, ptr %b0v8)
  %b0v65 = call ptr @vq_f11(ptr %b0v63, ptr %b0v8, ptr %b0v64, ptr %b0v3)
  %b0v66 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v62, i32 6, ptr %b0v65)
  %b0v67 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_67)
  %b0v68 = call ptr @vq_f0(i32 %b0v66, ptr %b0v67)
  %b0v69 = call ptr @vastitas_int_add_v1(ptr %b0v61, ptr %b0v68)
  %b0v70 = call ptr @vq_f2(ptr %b0v3)
  %b0v71 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v72 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p42, i32 2, i32 6, ptr %b0v71, i32 6, ptr %b0v8)
  %b0v73 = call ptr @vq_f12(ptr %b0v8, ptr %b0v72, ptr %b0v3)
  %b0v74 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v70, i32 6, ptr %b0v73)
  %b0v75 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_75)
  %b0v76 = call ptr @vq_f0(i32 %b0v74, ptr %b0v75)
  %b0v77 = call ptr @vastitas_int_add_v1(ptr %b0v69, ptr %b0v76)
  %b0v78 = call ptr @vq_f2(ptr %b0v3)
  %b0v79 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v78, i32 6, ptr %b0v8)
  %b0v80 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_80)
  %b0v81 = call ptr @vq_f0(i32 %b0v79, ptr %b0v80)
  %b0v82 = call ptr @vastitas_int_add_v1(ptr %b0v77, ptr %b0v81)
  %b0v83 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v17, i32 6, ptr %b0v8)
  %b0v84 = xor i32 %b0v83, 1
  %b0v85 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_85)
  %b0v86 = call ptr @vq_f0(i32 %b0v84, ptr %b0v85)
  %b0v87 = call ptr @vastitas_int_add_v1(ptr %b0v82, ptr %b0v86)
  %b0v88 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v17, i32 6, ptr %b0v17)
  %b0v89 = xor i32 %b0v88, 1
  %b0v90 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_90)
  %b0v91 = call ptr @vq_f0(i32 %b0v89, ptr %b0v90)
  %b0v92 = call ptr @vastitas_int_add_v1(ptr %b0v87, ptr %b0v91)
  %b0v93 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_93)
  %b0v94 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_94)
  %b0v95 = call i32 @vq_f1(ptr %b0v17, ptr %b0v93, ptr %b0v94)
  %b0v96 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_96)
  %b0v97 = call ptr @vq_f0(i32 %b0v95, ptr %b0v96)
  %b0v98 = call ptr @vastitas_int_add_v1(ptr %b0v92, ptr %b0v97)
  %b0v99 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v31, i32 6, ptr %b0v8)
  %b0v100 = xor i32 %b0v99, 1
  %b0v101 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_101)
  %b0v102 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_102)
  %b0v103 = call i32 @vq_f1(ptr %b0v31, ptr %b0v101, ptr %b0v102)
  %b0v104 = and i32 %b0v100, %b0v103
  %b0v105 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_105)
  %b0v106 = call ptr @vq_f0(i32 %b0v104, ptr %b0v105)
  %b0v107 = call ptr @vastitas_int_add_v1(ptr %b0v98, ptr %b0v106)
  %b0v108 = call ptr @vq_f13(ptr %b0v8, ptr %b0v3)
  %b0v109 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v110 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p47, i32 2, i32 6, ptr %b0v109, i32 6, ptr %b0v8)
  %b0v111 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v112 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p47, i32 2, i32 6, ptr %b0v111, i32 6, ptr %b0v110)
  %b0v113 = call ptr @vq_f14(ptr %b0v8, ptr %b0v110, ptr %b0v112, ptr %b0v3)
  %b0v114 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v108, i32 6, ptr %b0v113)
  %b0v115 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_115)
  %b0v116 = call ptr @vq_f0(i32 %b0v114, ptr %b0v115)
  %b0v117 = call ptr @vastitas_int_add_v1(ptr %b0v107, ptr %b0v116)
  %b0v118 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v119 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p50, i32 2, i32 6, ptr %b0v118, i32 6, ptr %b0v8)
  %b0v120 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v121 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p50, i32 2, i32 6, ptr %b0v120, i32 6, ptr %b0v119)
  %b0v122 = call ptr @vq_f15(ptr %b0v8, ptr %b0v119, ptr %b0v121, ptr %b0v3)
  %b0v123 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v124 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p53, i32 2, i32 6, ptr %b0v123, i32 6, ptr %b0v8)
  %b0v125 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v126 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p53, i32 2, i32 6, ptr %b0v125, i32 6, ptr %b0v124)
  %b0v127 = call ptr @vq_f16(ptr %b0v8, ptr %b0v124, ptr %b0v126, ptr %b0v3)
  %b0v128 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v122, i32 6, ptr %b0v127)
  %b0v129 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_129)
  %b0v130 = call ptr @vq_f0(i32 %b0v128, ptr %b0v129)
  %b0v131 = call ptr @vastitas_int_add_v1(ptr %b0v117, ptr %b0v130)
  %b0v132 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_132)
  %b0v133 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p16, i32 1, i32 0, ptr %b0v132)
  %b0v134 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_134)
  %b0v135 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 2, i32 6, ptr %b0v133, i32 0, ptr %b0v134)
  %b0v136 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v137 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p56, i32 2, i32 6, ptr %b0v136, i32 6, ptr %b0v8)
  %b0v138 = call ptr @vq_f17(ptr %b0v8, ptr %b0v137, ptr %b0v135)
  %b0v139 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v138, i32 6, ptr %b0v8)
  %b0v140 = xor i32 %b0v139, 1
  %b0v141 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_141)
  %b0v142 = call ptr @vq_f0(i32 %b0v140, ptr %b0v141)
  %b0v143 = call ptr @vastitas_int_add_v1(ptr %b0v131, ptr %b0v142)
  %b0v144 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_144)
  %b0v145 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_145)
  %b0v146 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v144, i32 0, ptr %b0v145)
  %b0v147 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_147)
  %b0v148 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_148)
  %b0v149 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v147, i32 0, ptr %b0v148)
  %b0v150 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_150)
  %b0v151 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_151)
  %b0v152 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 3, i32 6, ptr %b0v149, i32 0, ptr %b0v150, i32 0, ptr %b0v151)
  %b0v153 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 0)
  %b0v154 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p58, i32 2, i32 6, ptr %b0v153, i32 6, ptr %b0v146)
  %b0v155 = call ptr @vq_f18(ptr %b0v146, ptr %b0v154, ptr %b0v152)
  %b0v156 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_156)
  %b0v157 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_157)
  %b0v158 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v156, i32 0, ptr %b0v157)
  %b0v159 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_159)
  %b0v160 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_160)
  %b0v161 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 3, i32 6, ptr %b0v158, i32 0, ptr %b0v159, i32 0, ptr %b0v160)
  %b0v162 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v155, i32 6, ptr %b0v161)
  %b0v163 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_163)
  %b0v164 = call ptr @vq_f0(i32 %b0v162, ptr %b0v163)
  %b0v165 = call ptr @vastitas_int_add_v1(ptr %b0v143, ptr %b0v164)
  %b0v166 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_166)
  %b0v167 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_167)
  %b0v168 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v166, i32 0, ptr %b0v167)
  %b0v169 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_169)
  %b0v170 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_170)
  %b0v171 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v169, i32 0, ptr %b0v170)
  %b0v172 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_172)
  %b0v173 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_173)
  %b0v174 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 3, i32 6, ptr %b0v171, i32 0, ptr %b0v172, i32 0, ptr %b0v173)
  %b0v175 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v176 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p60, i32 2, i32 6, ptr %b0v175, i32 6, ptr %b0v168)
  %b0v177 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v178 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p60, i32 2, i32 6, ptr %b0v177, i32 6, ptr %b0v176)
  %b0v179 = call ptr @vq_f19(ptr %b0v168, ptr %b0v176, ptr %b0v178, ptr %b0v174)
  %b0v180 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_180)
  %b0v181 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_181)
  %b0v182 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v180, i32 0, ptr %b0v181)
  %b0v183 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_183)
  %b0v184 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_184)
  %b0v185 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 3, i32 6, ptr %b0v182, i32 0, ptr %b0v183, i32 0, ptr %b0v184)
  %b0v186 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v179, i32 6, ptr %b0v185)
  %b0v187 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_187)
  %b0v188 = call ptr @vq_f0(i32 %b0v186, ptr %b0v187)
  %b0v189 = call ptr @vastitas_int_add_v1(ptr %b0v165, ptr %b0v188)
  %b0v190 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_190)
  %b0v191 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_191)
  %b0v192 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v190, i32 0, ptr %b0v191)
  %b0v193 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_193)
  %b0v194 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_194)
  %b0v195 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v193, i32 0, ptr %b0v194)
  %b0v196 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_196)
  %b0v197 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_197)
  %b0v198 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 3, i32 6, ptr %b0v195, i32 0, ptr %b0v196, i32 0, ptr %b0v197)
  %b0v199 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p13, i32 0)
  %b0v200 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p63, i32 2, i32 6, ptr %b0v199, i32 6, ptr %b0v192)
  %b0v201 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 0)
  %b0v202 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p63, i32 2, i32 6, ptr %b0v201, i32 6, ptr %b0v200)
  %b0v203 = call ptr @vq_f20(ptr %b0v192, ptr %b0v200, ptr %b0v202, ptr %b0v198)
  %b0v204 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_204)
  %b0v205 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_205)
  %b0v206 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v204, i32 0, ptr %b0v205)
  %b0v207 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_207)
  %b0v208 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_208)
  %b0v209 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 3, i32 6, ptr %b0v206, i32 0, ptr %b0v207, i32 0, ptr %b0v208)
  %b0v210 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v203, i32 6, ptr %b0v209)
  %b0v211 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_211)
  %b0v212 = call ptr @vq_f0(i32 %b0v210, ptr %b0v211)
  %b0v213 = call ptr @vastitas_int_add_v1(ptr %b0v189, ptr %b0v212)
  %b0v214 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p4, i32 1, i32 6, ptr %b0v39)
  %b0v215 = call ptr @vastitas_int_pair_first_v1(ptr %b0v214)
  %b0v216 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_216)
  %b0v217 = call i32 @vastitas_int_eq_v1(ptr %b0v215, ptr %b0v216)
  %b0v218 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p5, i32 1, i32 6, ptr %b0v39)
  %b0v219 = call ptr @vastitas_int_pair_first_v1(ptr %b0v218)
  %b0v220 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_220)
  %b0v221 = call i32 @vastitas_int_eq_v1(ptr %b0v219, ptr %b0v220)
  %b0v222 = and i32 %b0v217, %b0v221
  %b0v223 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_223)
  %b0v224 = call ptr @vq_f0(i32 %b0v222, ptr %b0v223)
  %b0v225 = call ptr @vastitas_int_add_v1(ptr %b0v213, ptr %b0v224)
  %b0v226 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p22, i32 2, i32 6, ptr %b0v39, i32 6, ptr %b0v45)
  %b0v227 = call ptr @vastitas_int_pair_first_v1(ptr %b0v226)
  %b0v228 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_228)
  %b0v229 = call i32 @vastitas_int_eq_v1(ptr %b0v227, ptr %b0v228)
  %b0v230 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p22, i32 2, i32 6, ptr %b0v39, i32 6, ptr %b0v45)
  %b0v231 = call ptr @vastitas_int_pair_second_v1(ptr %b0v230)
  %b0v232 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_232)
  %b0v233 = call i32 @vastitas_int_eq_v1(ptr %b0v231, ptr %b0v232)
  %b0v234 = and i32 %b0v229, %b0v233
  %b0v235 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_235)
  %b0v236 = call ptr @vq_f0(i32 %b0v234, ptr %b0v235)
  %b0v237 = call ptr @vastitas_int_add_v1(ptr %b0v225, ptr %b0v236)
  %b0v238 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_238)
  %b0v239 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_239)
  %b0v240 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v238, i32 0, ptr %b0v239)
  %b0v241 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_241)
  %b0v242 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_242)
  %b0v243 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 3, i32 6, ptr %b0v240, i32 0, ptr %b0v241, i32 0, ptr %b0v242)
  %b0v244 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p22, i32 2, i32 6, ptr %b0v39, i32 6, ptr %b0v243)
  %b0v245 = call ptr @vastitas_int_pair_second_v1(ptr %b0v244)
  %b0v246 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_246)
  %b0v247 = call i32 @vastitas_int_eq_v1(ptr %b0v245, ptr %b0v246)
  %b0v248 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_248)
  %b0v249 = call ptr @vq_f0(i32 %b0v247, ptr %b0v248)
  %b0v250 = call ptr @vastitas_int_add_v1(ptr %b0v237, ptr %b0v249)
  %b0v251 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_251)
  %b0v252 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_252)
  %b0v253 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v251, i32 0, ptr %b0v252)
  %b0v254 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p20, i32 2, i32 6, ptr %b0v45, i32 6, ptr %b0v253)
  %b0v255 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_255)
  %b0v256 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_256)
  %b0v257 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p17, i32 2, i32 0, ptr %b0v255, i32 0, ptr %b0v256)
  %b0v258 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_258)
  %b0v259 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_259)
  %b0v260 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 3, i32 6, ptr %b0v257, i32 0, ptr %b0v258, i32 0, ptr %b0v259)
  %b0v261 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p21, i32 2, i32 6, ptr %b0v45, i32 6, ptr %b0v260)
  %b0v262 = and i32 %b0v254, %b0v261
  %b0v263 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_263)
  %b0v264 = call ptr @vq_f0(i32 %b0v262, ptr %b0v263)
  %b0v265 = call ptr @vastitas_int_add_v1(ptr %b0v250, ptr %b0v264)
  %b0v266 = call ptr @vq_f2(ptr %b0v3)
  %b0v267 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v268 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p66, i32 2, i32 6, ptr %b0v267, i32 6, ptr %b0v8)
  %b0v269 = call ptr @vq_f21(ptr %b0v8, ptr %b0v268, ptr %b0v266)
  %b0v270 = call ptr @vq_f2(ptr %b0v3)
  %b0v271 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v269, i32 6, ptr %b0v270)
  %b0v272 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_272)
  %b0v273 = call ptr @vq_f0(i32 %b0v271, ptr %b0v272)
  %b0v274 = call ptr @vastitas_int_add_v1(ptr %b0v265, ptr %b0v273)
  %b0v275 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 0)
  %b0v276 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p68, i32 2, i32 6, ptr %b0v275, i32 6, ptr %b0v8)
  %b0v277 = call ptr @vq_f22(ptr %b0v8, ptr %b0v276, ptr %b0v31)
  %b0v278 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v277, i32 6, ptr %b0v8)
  %b0v279 = xor i32 %b0v278, 1
  %b0v280 = call ptr @vastitas_int_decimal_v1(ptr @c3_0_280)
  %b0v281 = call ptr @vq_f0(i32 %b0v279, ptr %b0v280)
  %b0v282 = call ptr @vastitas_int_add_v1(ptr %b0v274, ptr %b0v281)
  br label %e0_1
e0_1:
  call void @vastitas_retain_v1(ptr %b0v282)
  call void @vastitas_release_v1(ptr %b0v281)
  call void @vastitas_release_v1(ptr %b0v280)
  call void @vastitas_release_v1(ptr %b0v277)
  call void @vastitas_release_v1(ptr %b0v276)
  call void @vastitas_release_v1(ptr %b0v275)
  call void @vastitas_release_v1(ptr %b0v274)
  call void @vastitas_release_v1(ptr %b0v273)
  call void @vastitas_release_v1(ptr %b0v272)
  call void @vastitas_release_v1(ptr %b0v270)
  call void @vastitas_release_v1(ptr %b0v269)
  call void @vastitas_release_v1(ptr %b0v268)
  call void @vastitas_release_v1(ptr %b0v267)
  call void @vastitas_release_v1(ptr %b0v266)
  call void @vastitas_release_v1(ptr %b0v265)
  call void @vastitas_release_v1(ptr %b0v264)
  call void @vastitas_release_v1(ptr %b0v263)
  call void @vastitas_release_v1(ptr %b0v260)
  call void @vastitas_release_v1(ptr %b0v259)
  call void @vastitas_release_v1(ptr %b0v258)
  call void @vastitas_release_v1(ptr %b0v257)
  call void @vastitas_release_v1(ptr %b0v256)
  call void @vastitas_release_v1(ptr %b0v255)
  call void @vastitas_release_v1(ptr %b0v253)
  call void @vastitas_release_v1(ptr %b0v252)
  call void @vastitas_release_v1(ptr %b0v251)
  call void @vastitas_release_v1(ptr %b0v250)
  call void @vastitas_release_v1(ptr %b0v249)
  call void @vastitas_release_v1(ptr %b0v248)
  call void @vastitas_release_v1(ptr %b0v246)
  call void @vastitas_release_v1(ptr %b0v245)
  call void @vastitas_release_v1(ptr %b0v244)
  call void @vastitas_release_v1(ptr %b0v243)
  call void @vastitas_release_v1(ptr %b0v242)
  call void @vastitas_release_v1(ptr %b0v241)
  call void @vastitas_release_v1(ptr %b0v240)
  call void @vastitas_release_v1(ptr %b0v239)
  call void @vastitas_release_v1(ptr %b0v238)
  call void @vastitas_release_v1(ptr %b0v237)
  call void @vastitas_release_v1(ptr %b0v236)
  call void @vastitas_release_v1(ptr %b0v235)
  call void @vastitas_release_v1(ptr %b0v232)
  call void @vastitas_release_v1(ptr %b0v231)
  call void @vastitas_release_v1(ptr %b0v230)
  call void @vastitas_release_v1(ptr %b0v228)
  call void @vastitas_release_v1(ptr %b0v227)
  call void @vastitas_release_v1(ptr %b0v226)
  call void @vastitas_release_v1(ptr %b0v225)
  call void @vastitas_release_v1(ptr %b0v224)
  call void @vastitas_release_v1(ptr %b0v223)
  call void @vastitas_release_v1(ptr %b0v220)
  call void @vastitas_release_v1(ptr %b0v219)
  call void @vastitas_release_v1(ptr %b0v218)
  call void @vastitas_release_v1(ptr %b0v216)
  call void @vastitas_release_v1(ptr %b0v215)
  call void @vastitas_release_v1(ptr %b0v214)
  call void @vastitas_release_v1(ptr %b0v213)
  call void @vastitas_release_v1(ptr %b0v212)
  call void @vastitas_release_v1(ptr %b0v211)
  call void @vastitas_release_v1(ptr %b0v209)
  call void @vastitas_release_v1(ptr %b0v208)
  call void @vastitas_release_v1(ptr %b0v207)
  call void @vastitas_release_v1(ptr %b0v206)
  call void @vastitas_release_v1(ptr %b0v205)
  call void @vastitas_release_v1(ptr %b0v204)
  call void @vastitas_release_v1(ptr %b0v203)
  call void @vastitas_release_v1(ptr %b0v202)
  call void @vastitas_release_v1(ptr %b0v201)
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
  call void @vastitas_release_v1(ptr %b0v171)
  call void @vastitas_release_v1(ptr %b0v170)
  call void @vastitas_release_v1(ptr %b0v169)
  call void @vastitas_release_v1(ptr %b0v168)
  call void @vastitas_release_v1(ptr %b0v167)
  call void @vastitas_release_v1(ptr %b0v166)
  call void @vastitas_release_v1(ptr %b0v165)
  call void @vastitas_release_v1(ptr %b0v164)
  call void @vastitas_release_v1(ptr %b0v163)
  call void @vastitas_release_v1(ptr %b0v161)
  call void @vastitas_release_v1(ptr %b0v160)
  call void @vastitas_release_v1(ptr %b0v159)
  call void @vastitas_release_v1(ptr %b0v158)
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
  call void @vastitas_release_v1(ptr %b0v147)
  call void @vastitas_release_v1(ptr %b0v146)
  call void @vastitas_release_v1(ptr %b0v145)
  call void @vastitas_release_v1(ptr %b0v144)
  call void @vastitas_release_v1(ptr %b0v143)
  call void @vastitas_release_v1(ptr %b0v142)
  call void @vastitas_release_v1(ptr %b0v141)
  call void @vastitas_release_v1(ptr %b0v138)
  call void @vastitas_release_v1(ptr %b0v137)
  call void @vastitas_release_v1(ptr %b0v136)
  call void @vastitas_release_v1(ptr %b0v135)
  call void @vastitas_release_v1(ptr %b0v134)
  call void @vastitas_release_v1(ptr %b0v133)
  call void @vastitas_release_v1(ptr %b0v132)
  call void @vastitas_release_v1(ptr %b0v131)
  call void @vastitas_release_v1(ptr %b0v130)
  call void @vastitas_release_v1(ptr %b0v129)
  call void @vastitas_release_v1(ptr %b0v127)
  call void @vastitas_release_v1(ptr %b0v126)
  call void @vastitas_release_v1(ptr %b0v125)
  call void @vastitas_release_v1(ptr %b0v124)
  call void @vastitas_release_v1(ptr %b0v123)
  call void @vastitas_release_v1(ptr %b0v122)
  call void @vastitas_release_v1(ptr %b0v121)
  call void @vastitas_release_v1(ptr %b0v120)
  call void @vastitas_release_v1(ptr %b0v119)
  call void @vastitas_release_v1(ptr %b0v118)
  call void @vastitas_release_v1(ptr %b0v117)
  call void @vastitas_release_v1(ptr %b0v116)
  call void @vastitas_release_v1(ptr %b0v115)
  call void @vastitas_release_v1(ptr %b0v113)
  call void @vastitas_release_v1(ptr %b0v112)
  call void @vastitas_release_v1(ptr %b0v111)
  call void @vastitas_release_v1(ptr %b0v110)
  call void @vastitas_release_v1(ptr %b0v109)
  call void @vastitas_release_v1(ptr %b0v108)
  call void @vastitas_release_v1(ptr %b0v107)
  call void @vastitas_release_v1(ptr %b0v106)
  call void @vastitas_release_v1(ptr %b0v105)
  call void @vastitas_release_v1(ptr %b0v102)
  call void @vastitas_release_v1(ptr %b0v101)
  call void @vastitas_release_v1(ptr %b0v98)
  call void @vastitas_release_v1(ptr %b0v97)
  call void @vastitas_release_v1(ptr %b0v96)
  call void @vastitas_release_v1(ptr %b0v94)
  call void @vastitas_release_v1(ptr %b0v93)
  call void @vastitas_release_v1(ptr %b0v92)
  call void @vastitas_release_v1(ptr %b0v91)
  call void @vastitas_release_v1(ptr %b0v90)
  call void @vastitas_release_v1(ptr %b0v87)
  call void @vastitas_release_v1(ptr %b0v86)
  call void @vastitas_release_v1(ptr %b0v85)
  call void @vastitas_release_v1(ptr %b0v82)
  call void @vastitas_release_v1(ptr %b0v81)
  call void @vastitas_release_v1(ptr %b0v80)
  call void @vastitas_release_v1(ptr %b0v78)
  call void @vastitas_release_v1(ptr %b0v77)
  call void @vastitas_release_v1(ptr %b0v76)
  call void @vastitas_release_v1(ptr %b0v75)
  call void @vastitas_release_v1(ptr %b0v73)
  call void @vastitas_release_v1(ptr %b0v72)
  call void @vastitas_release_v1(ptr %b0v71)
  call void @vastitas_release_v1(ptr %b0v70)
  call void @vastitas_release_v1(ptr %b0v69)
  call void @vastitas_release_v1(ptr %b0v68)
  call void @vastitas_release_v1(ptr %b0v67)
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
  %b1v0 = phi ptr [ %b0v282, %e0_1 ]
  %b1v1 = phi ptr [ %b0v282, %e0_1 ]
  call void @vastitas_print_v1(ptr @show1, i64 8, i32 0, ptr %b1v0, i32 0)
  %b1v2 = call ptr @vastitas_int_decimal_v1(ptr @c3_1_2)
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
  %b2v0 = call ptr @vastitas_int_decimal_v1(ptr @c3_2_0)
  br label %e2_4
e2_4:
  br label %b4
; block ()
b3:
  %b3v0 = call ptr @vastitas_int_decimal_v1(ptr @c3_3_0)
  br label %e3_4
e3_4:
  br label %b4
; block (Int)
b4:
  %b4v0 = phi ptr [ %b2v0, %e2_4 ], [ %b3v0, %e3_4 ]
  ret ptr %b4v0
}
; flow -> Indexed
define internal ptr @vq_f4(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p24, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f5(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p26, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f6(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p29, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p28, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f7(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p31, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f8(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f9(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p35, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f10(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p39, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p38, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f11(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p41, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v3)
  ret ptr %b0v4
}
; flow -> Indexed
define internal ptr @vq_f12(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p43, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f13(ptr %b0v0, ptr %b0v1) {
; block (Indexed, Indexed)
b0:
  %b0v2 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p44, i32 2, i32 6, ptr %b0v2, i32 6, ptr %b0v0)
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p44, i32 2, i32 6, ptr %b0v4, i32 6, ptr %b0v3)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p46, i32 3, i32 6, ptr %b0v3, i32 6, ptr %b0v5, i32 6, ptr %b0v1)
  %b0v7 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p45, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v3, i32 6, ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v6)
  call void @vastitas_release_v1(ptr %b0v5)
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v3)
  call void @vastitas_release_v1(ptr %b0v2)
  ret ptr %b0v7
}
; flow -> Indexed
define internal ptr @vq_f14(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p49, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p48, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f15(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p52, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p51, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f16(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p55, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p54, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f17(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p57, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f18(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p59, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f19(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p62, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p61, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f20(ptr %b0v0, ptr %b0v1, ptr %b0v2, ptr %b0v3) {
; block (Indexed, Indexed, Indexed, Indexed)
b0:
  %b0v4 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p65, i32 3, i32 6, ptr %b0v1, i32 6, ptr %b0v2, i32 6, ptr %b0v3)
  %b0v5 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p64, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v4)
  ret ptr %b0v5
}
; flow -> Indexed
define internal ptr @vq_f21(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p67, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f22(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p69, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f3()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  %final = call i32 @vastitas_output_finish_v1(i32 %status)
  ret i32 %final
}
