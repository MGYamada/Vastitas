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
@p0 = private constant [11 x i8] c"14 2 0 1 0\00"
@p1 = private constant [31 x i8] c"14 2 0 1 2 2 2 0 2 1 2 0 2 2 1\00"
@p2 = private constant [33 x i8] c"14 2 0 1 2 2 2 0 -1 1 2 0 2 -1 1\00"
@p3 = private constant [31 x i8] c"14 2 0 1 2 2 2 0 2 1 2 0 2 2 1\00"
@p4 = private constant [11 x i8] c"14 0 0 1 0\00"
@p5 = private constant [11 x i8] c"14 0 0 1 0\00"
@p6 = private constant [17 x i8] c"14 0 0 1 1 0 8 1\00"
@p7 = private constant [17 x i8] c"14 0 0 1 1 0 8 1\00"
@p8 = private constant [18 x i8] c"14 0 0 1 1 0 -4 1\00"
@p9 = private constant [18 x i8] c"14 0 0 1 1 0 -4 1\00"
@p10 = private constant [3 x i8] c"17\00"
@p11 = private constant [3 x i8] c"17\00"
@p12 = private constant [3 x i8] c"17\00"
@p13 = private constant [3 x i8] c"16\00"
@p14 = private constant [3 x i8] c"20\00"
@p15 = private constant [3 x i8] c"20\00"
@p16 = private constant [5 x i8] c"24 0\00"
@p17 = private constant [5 x i8] c"24 1\00"
@p18 = private constant [3 x i8] c"22\00"
@p19 = private constant [3 x i8] c"22\00"
@p20 = private constant [3 x i8] c"23\00"
@p21 = private constant [25 x i8] c"30 2 2 1 1 0 1 2 0 1 1 1\00"
@p22 = private constant [27 x i8] c"43 2 2 0 0 2 0 0 1 1 1 1 1\00"
@p23 = private constant [33 x i8] c"43 2 2 0 1 0 1 1 2 0 0 1 1 1 1 1\00"
@p24 = private constant [48 x i8] c"43 2 2 1 0 2 1 0 2 0 1 0 2 1 2 1 1 1 1 1 0 -2 1\00"
@p25 = private constant [54 x i8] c"43 2 2 1 0 2 1 1 0 1 1 2 0 1 0 2 1 2 1 1 1 1 1 0 -2 1\00"
@p26 = private constant [62 x i8] c"43 2 2 1 0 2 1 1 0 1 1 2 0 1 0 2 1 3 1 2 1 1 1 1 -4 1 1 0 4 1\00"
@p27 = private constant [31 x i8] c"44 2 2 0 0 2 0 0 1 1 1 1 1 0 1\00"
@p28 = private constant [37 x i8] c"44 2 2 0 1 0 1 1 2 0 0 1 1 1 1 1 0 1\00"
@p29 = private constant [52 x i8] c"44 2 2 1 0 2 1 0 2 0 1 0 2 1 2 1 1 1 1 1 0 -2 1 0 1\00"
@p30 = private constant [58 x i8] c"44 2 2 1 0 2 1 1 0 1 1 2 0 1 0 2 1 2 1 1 1 1 1 0 -2 1 0 1\00"
@p31 = private constant [89 x i8] c"44 2 2 1 2 1 0 1 1 1 2 0 1 1 1 2 1 2 0 1 1 1 1 2 1 0 -1 1 2 3 1 0 0 -1 1 3 0 0 1 1 1 1 1\00"
@p32 = private constant [65 x i8] c"45 2 2 2 0 1 1 2 0 2 1 1 3 3 2 0 0 -1 1 3 0 2 0 -1 1 3 0 0 2 1 1\00"
@p33 = private constant [65 x i8] c"46 2 2 2 0 1 1 2 0 2 1 1 3 3 2 0 0 -1 1 3 0 2 0 -1 1 3 0 0 2 1 1\00"
@p34 = private constant [156 x i8] c"47 2 2 2 0 1 1 2 0 2 1 1 3 3 2 0 0 -1 1 3 0 2 0 -1 1 3 0 0 2 1 1 2 2 2 3 1 0 0 1 1 3 0 0 1 1 1 1 3 0 1 0 1 1 2 1 3 0 1 0 1 1 2 3 1 0 0 -1 1 3 0 0 1 1 1 0 0\00"
@p35 = private constant [156 x i8] c"47 2 2 2 0 1 1 2 0 2 1 1 3 3 2 0 0 -1 1 3 0 2 0 -1 1 3 0 0 2 1 1 2 2 2 3 1 0 0 1 1 3 0 0 1 1 1 1 3 0 1 0 1 1 2 1 3 0 1 0 1 1 2 3 1 0 0 -1 1 3 0 0 1 1 1 0 1\00"
@p36 = private constant [156 x i8] c"47 2 2 2 0 1 1 2 0 2 1 1 3 3 2 0 0 -1 1 3 0 2 0 -1 1 3 0 0 2 1 1 2 2 2 3 1 0 0 1 1 3 0 0 1 1 1 1 3 0 1 0 1 1 2 1 3 0 1 0 1 1 2 3 1 0 0 -1 1 3 0 0 1 1 1 1 1\00"
@p37 = private constant [59 x i8] c"31 2 2 2 0 1 1 2 0 2 1 1 1 2 0 2 1 2 2 2 2 0 1 1 2 0 2 1 1\00"
@p38 = private constant [3 x i8] c"19\00"
@p39 = private constant [15 x i8] c"48 1 2 1 0 1 0\00"
@p40 = private constant [3 x i8] c"20\00"
@p41 = private constant [3 x i8] c"19\00"
@p42 = private constant [37 x i8] c"48 1 2 1 1 2 1 0 -2 1 1 1 2 0 1 -2 1\00"
@p43 = private constant [3 x i8] c"20\00"
@p44 = private constant [3 x i8] c"19\00"
@p45 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 4 1 1 1 2 0 1 4 1\00"
@p46 = private constant [3 x i8] c"20\00"
@p47 = private constant [3 x i8] c"19\00"
@p48 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 4 1 1 1 2 0 1 4 1\00"
@p49 = private constant [3 x i8] c"20\00"
@p50 = private constant [3 x i8] c"19\00"
@p51 = private constant [35 x i8] c"48 1 2 1 1 2 1 0 4 1 1 1 2 0 1 4 1\00"
@p52 = private constant [3 x i8] c"20\00"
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
; flow -> Bool
define internal i32 @vq_f1(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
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
; flow -> Int
@c2_0_1 = private constant [2 x i8] c"3\00"
@c2_0_2 = private constant [2 x i8] c"4\00"
@c2_0_4 = private constant [2 x i8] c"1\00"
@c2_0_5 = private constant [2 x i8] c"0\00"
@c2_0_7 = private constant [2 x i8] c"1\00"
@c2_0_8 = private constant [2 x i8] c"2\00"
@c2_0_10 = private constant [2 x i8] c"0\00"
@c2_0_11 = private constant [2 x i8] c"0\00"
@c2_0_24 = private constant [2 x i8] c"1\00"
@c2_0_38 = private constant [2 x i8] c"0\00"
@c2_0_39 = private constant [2 x i8] c"1\00"
@c2_0_43 = private constant [2 x i8] c"1\00"
@c2_0_44 = private constant [2 x i8] c"1\00"
@c2_0_48 = private constant [2 x i8] c"0\00"
@c2_0_49 = private constant [2 x i8] c"1\00"
@c2_0_53 = private constant [2 x i8] c"1\00"
@c2_0_54 = private constant [2 x i8] c"1\00"
@c2_0_58 = private constant [3 x i8] c"-6\00"
@c2_0_59 = private constant [2 x i8] c"1\00"
@c2_0_62 = private constant [2 x i8] c"2\00"
@c2_0_70 = private constant [2 x i8] c"1\00"
@c2_0_73 = private constant [2 x i8] c"0\00"
@c2_0_74 = private constant [2 x i8] c"0\00"
@c2_0_80 = private constant [2 x i8] c"1\00"
@c2_0_83 = private constant [3 x i8] c"-2\00"
@c2_0_84 = private constant [3 x i8] c"-4\00"
@c2_0_88 = private constant [2 x i8] c"4\00"
@c2_0_93 = private constant [2 x i8] c"1\00"
@c2_0_97 = private constant [2 x i8] c"4\00"
@c2_0_98 = private constant [2 x i8] c"8\00"
@c2_0_103 = private constant [2 x i8] c"1\00"
@c2_0_107 = private constant [3 x i8] c"12\00"
@c2_0_108 = private constant [3 x i8] c"16\00"
@c2_0_114 = private constant [2 x i8] c"1\00"
@c2_0_118 = private constant [2 x i8] c"0\00"
@c2_0_119 = private constant [2 x i8] c"0\00"
@c2_0_123 = private constant [2 x i8] c"8\00"
@c2_0_126 = private constant [2 x i8] c"5\00"
@c2_0_129 = private constant [3 x i8] c"-5\00"
@c2_0_133 = private constant [2 x i8] c"1\00"
@c2_0_137 = private constant [3 x i8] c"-1\00"
@c2_0_141 = private constant [2 x i8] c"4\00"
@c2_0_146 = private constant [2 x i8] c"0\00"
@c2_0_151 = private constant [3 x i8] c"16\00"
@c2_0_154 = private constant [2 x i8] c"5\00"
@c2_0_158 = private constant [2 x i8] c"3\00"
@c2_0_159 = private constant [2 x i8] c"5\00"
@c2_0_161 = private constant [2 x i8] c"5\00"
@c2_0_165 = private constant [2 x i8] c"4\00"
@c2_0_166 = private constant [2 x i8] c"5\00"
@c2_0_169 = private constant [3 x i8] c"-5\00"
@c2_0_173 = private constant [3 x i8] c"-3\00"
@c2_0_174 = private constant [2 x i8] c"5\00"
@c2_0_177 = private constant [3 x i8] c"-5\00"
@c2_0_181 = private constant [3 x i8] c"-4\00"
@c2_0_182 = private constant [2 x i8] c"5\00"
@c2_0_185 = private constant [2 x i8] c"5\00"
@c2_0_188 = private constant [2 x i8] c"5\00"
@c2_0_193 = private constant [2 x i8] c"1\00"
@c2_0_194 = private constant [2 x i8] c"1\00"
@c2_0_197 = private constant [2 x i8] c"1\00"
@c2_0_200 = private constant [2 x i8] c"1\00"
@c2_0_201 = private constant [2 x i8] c"0\00"
@c2_0_205 = private constant [3 x i8] c"-1\00"
@c2_0_208 = private constant [3 x i8] c"-1\00"
@c2_0_209 = private constant [2 x i8] c"0\00"
@c2_0_213 = private constant [3 x i8] c"32\00"
@c2_0_216 = private constant [2 x i8] c"5\00"
@c2_0_219 = private constant [2 x i8] c"4\00"
@c2_0_220 = private constant [2 x i8] c"5\00"
@c2_0_222 = private constant [2 x i8] c"5\00"
@c2_0_225 = private constant [2 x i8] c"2\00"
@c2_0_226 = private constant [2 x i8] c"5\00"
@c2_0_229 = private constant [2 x i8] c"5\00"
@c2_0_232 = private constant [2 x i8] c"1\00"
@c2_0_233 = private constant [2 x i8] c"5\00"
@c2_0_236 = private constant [3 x i8] c"-5\00"
@c2_0_239 = private constant [2 x i8] c"1\00"
@c2_0_240 = private constant [2 x i8] c"5\00"
@c2_0_243 = private constant [3 x i8] c"-5\00"
@c2_0_246 = private constant [3 x i8] c"-2\00"
@c2_0_247 = private constant [2 x i8] c"5\00"
@c2_0_250 = private constant [3 x i8] c"-5\00"
@c2_0_253 = private constant [2 x i8] c"4\00"
@c2_0_254 = private constant [2 x i8] c"5\00"
@c2_0_257 = private constant [2 x i8] c"1\00"
@c2_0_260 = private constant [2 x i8] c"1\00"
@c2_0_261 = private constant [2 x i8] c"1\00"
@c2_0_264 = private constant [2 x i8] c"1\00"
@c2_0_267 = private constant [2 x i8] c"0\00"
@c2_0_268 = private constant [2 x i8] c"1\00"
@c2_0_271 = private constant [3 x i8] c"64\00"
@c2_0_274 = private constant [2 x i8] c"4\00"
@c2_0_278 = private constant [2 x i8] c"0\00"
@c2_0_279 = private constant [2 x i8] c"0\00"
@c2_0_281 = private constant [2 x i8] c"0\00"
@c2_0_285 = private constant [2 x i8] c"0\00"
@c2_0_286 = private constant [2 x i8] c"0\00"
@c2_0_289 = private constant [2 x i8] c"4\00"
@c2_0_292 = private constant [2 x i8] c"0\00"
@c2_0_293 = private constant [2 x i8] c"0\00"
@c2_0_296 = private constant [2 x i8] c"0\00"
@c2_0_299 = private constant [2 x i8] c"0\00"
@c2_0_300 = private constant [2 x i8] c"0\00"
@c2_0_303 = private constant [4 x i8] c"128\00"
@c2_0_307 = private constant [2 x i8] c"8\00"
@c2_0_308 = private constant [3 x i8] c"25\00"
@c2_0_311 = private constant [2 x i8] c"0\00"
@c2_0_312 = private constant [2 x i8] c"1\00"
@c2_0_316 = private constant [2 x i8] c"0\00"
@c2_0_317 = private constant [2 x i8] c"0\00"
@c2_0_320 = private constant [4 x i8] c"256\00"
@c2_1_2 = private constant [2 x i8] c"0\00"
@c2_2_0 = private constant [2 x i8] c"0\00"
@c2_3_0 = private constant [2 x i8] c"1\00"
define internal ptr @vq_f2() {
; block ()
b0:
  %b0v0 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p10, i32 0)
  %b0v1 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_1)
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_2)
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 2, i32 0, ptr %b0v1, i32 0, ptr %b0v2)
  %b0v4 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_4)
  %b0v5 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_5)
  %b0v6 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 2, i32 0, ptr %b0v4, i32 0, ptr %b0v5)
  %b0v7 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_7)
  %b0v8 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_8)
  %b0v9 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 2, i32 0, ptr %b0v7, i32 0, ptr %b0v8)
  %b0v10 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_10)
  %b0v11 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_11)
  %b0v12 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p12, i32 2, i32 0, ptr %b0v10, i32 0, ptr %b0v11)
  %b0v13 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p4, i32 0)
  %b0v14 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p5, i32 0)
  %b0v15 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p13, i32 2, i32 6, ptr %b0v13, i32 6, ptr %b0v14)
  %b0v16 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p6, i32 0)
  %b0v17 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p7, i32 0)
  %b0v18 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p13, i32 2, i32 6, ptr %b0v16, i32 6, ptr %b0v17)
  %b0v19 = and i32 %b0v15, %b0v18
  %b0v20 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p8, i32 0)
  %b0v21 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p9, i32 0)
  %b0v22 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p13, i32 2, i32 6, ptr %b0v20, i32 6, ptr %b0v21)
  %b0v23 = and i32 %b0v19, %b0v22
  %b0v24 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_24)
  %b0v25 = call ptr @vq_f0(i32 %b0v23, ptr %b0v24)
  %b0v26 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p22, i32 1, i32 6, ptr %b0v0)
  %b0v27 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p23, i32 1, i32 6, ptr %b0v0)
  %b0v28 = xor i32 %b0v27, 1
  %b0v29 = and i32 %b0v26, %b0v28
  %b0v30 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p24, i32 1, i32 6, ptr %b0v0)
  %b0v31 = and i32 %b0v29, %b0v30
  %b0v32 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p25, i32 1, i32 6, ptr %b0v0)
  %b0v33 = xor i32 %b0v32, 1
  %b0v34 = and i32 %b0v31, %b0v33
  %b0v35 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p26, i32 1, i32 6, ptr %b0v0)
  %b0v36 = and i32 %b0v34, %b0v35
  %b0v37 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p27, i32 1, i32 6, ptr %b0v0)
  %b0v38 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_38)
  %b0v39 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_39)
  %b0v40 = call i32 @vq_f1(ptr %b0v37, ptr %b0v38, ptr %b0v39)
  %b0v41 = and i32 %b0v36, %b0v40
  %b0v42 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p28, i32 1, i32 6, ptr %b0v0)
  %b0v43 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_43)
  %b0v44 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_44)
  %b0v45 = call i32 @vq_f1(ptr %b0v42, ptr %b0v43, ptr %b0v44)
  %b0v46 = and i32 %b0v41, %b0v45
  %b0v47 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p29, i32 1, i32 6, ptr %b0v0)
  %b0v48 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_48)
  %b0v49 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_49)
  %b0v50 = call i32 @vq_f1(ptr %b0v47, ptr %b0v48, ptr %b0v49)
  %b0v51 = and i32 %b0v46, %b0v50
  %b0v52 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p30, i32 1, i32 6, ptr %b0v0)
  %b0v53 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_53)
  %b0v54 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_54)
  %b0v55 = call i32 @vq_f1(ptr %b0v52, ptr %b0v53, ptr %b0v54)
  %b0v56 = and i32 %b0v51, %b0v55
  %b0v57 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p31, i32 1, i32 6, ptr %b0v3)
  %b0v58 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_58)
  %b0v59 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_59)
  %b0v60 = call i32 @vq_f1(ptr %b0v57, ptr %b0v58, ptr %b0v59)
  %b0v61 = and i32 %b0v56, %b0v60
  %b0v62 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_62)
  %b0v63 = call ptr @vq_f0(i32 %b0v61, ptr %b0v62)
  %b0v64 = call ptr @vastitas_int_add_v1(ptr %b0v25, ptr %b0v63)
  %b0v65 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 0)
  %b0v66 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p3, i32 0)
  %b0v67 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p13, i32 2, i32 6, ptr %b0v65, i32 6, ptr %b0v66)
  %b0v68 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p0, i32 0)
  %b0v69 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p38, i32 2, i32 6, ptr %b0v68, i32 6, ptr %b0v3)
  %b0v70 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_70)
  %b0v71 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p40, i32 2, i32 6, ptr %b0v69, i32 0, ptr %b0v70)
  %b0v72 = call ptr @vq_f3(ptr %b0v3, ptr %b0v69, ptr %b0v71)
  %b0v73 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_73)
  %b0v74 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_74)
  %b0v75 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 3, i32 6, ptr %b0v3, i32 0, ptr %b0v73, i32 0, ptr %b0v74)
  %b0v76 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v72, i32 6, ptr %b0v75)
  %b0v77 = and i32 %b0v67, %b0v76
  %b0v78 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p2, i32 0)
  %b0v79 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p41, i32 2, i32 6, ptr %b0v78, i32 6, ptr %b0v9)
  %b0v80 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_80)
  %b0v81 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p43, i32 2, i32 6, ptr %b0v79, i32 0, ptr %b0v80)
  %b0v82 = call ptr @vq_f4(ptr %b0v9, ptr %b0v79, ptr %b0v81)
  %b0v83 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_83)
  %b0v84 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_84)
  %b0v85 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 3, i32 6, ptr %b0v9, i32 0, ptr %b0v83, i32 0, ptr %b0v84)
  %b0v86 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v82, i32 6, ptr %b0v85)
  %b0v87 = and i32 %b0v77, %b0v86
  %b0v88 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_88)
  %b0v89 = call ptr @vq_f0(i32 %b0v87, ptr %b0v88)
  %b0v90 = call ptr @vastitas_int_add_v1(ptr %b0v64, ptr %b0v89)
  %b0v91 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 0)
  %b0v92 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p44, i32 2, i32 6, ptr %b0v91, i32 6, ptr %b0v9)
  %b0v93 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_93)
  %b0v94 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p46, i32 2, i32 6, ptr %b0v92, i32 0, ptr %b0v93)
  %b0v95 = call ptr @vq_f5(ptr %b0v9, ptr %b0v92, ptr %b0v94)
  %b0v96 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 1, i32 6, ptr %b0v95)
  %b0v97 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_97)
  %b0v98 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_98)
  %b0v99 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 3, i32 6, ptr %b0v9, i32 0, ptr %b0v97, i32 0, ptr %b0v98)
  %b0v100 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v96, i32 6, ptr %b0v99)
  %b0v101 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 0)
  %b0v102 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p47, i32 2, i32 6, ptr %b0v101, i32 6, ptr %b0v3)
  %b0v103 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_103)
  %b0v104 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p49, i32 2, i32 6, ptr %b0v102, i32 0, ptr %b0v103)
  %b0v105 = call ptr @vq_f6(ptr %b0v3, ptr %b0v102, ptr %b0v104)
  %b0v106 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 1, i32 6, ptr %b0v105)
  %b0v107 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_107)
  %b0v108 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_108)
  %b0v109 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 3, i32 6, ptr %b0v3, i32 0, ptr %b0v107, i32 0, ptr %b0v108)
  %b0v110 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v106, i32 6, ptr %b0v109)
  %b0v111 = and i32 %b0v100, %b0v110
  %b0v112 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p1, i32 0)
  %b0v113 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p50, i32 2, i32 6, ptr %b0v112, i32 6, ptr %b0v12)
  %b0v114 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_114)
  %b0v115 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p52, i32 2, i32 6, ptr %b0v113, i32 0, ptr %b0v114)
  %b0v116 = call ptr @vq_f7(ptr %b0v12, ptr %b0v113, ptr %b0v115)
  %b0v117 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 1, i32 6, ptr %b0v116)
  %b0v118 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_118)
  %b0v119 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_119)
  %b0v120 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p15, i32 3, i32 6, ptr %b0v12, i32 0, ptr %b0v118, i32 0, ptr %b0v119)
  %b0v121 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p19, i32 2, i32 6, ptr %b0v117, i32 6, ptr %b0v120)
  %b0v122 = and i32 %b0v111, %b0v121
  %b0v123 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_123)
  %b0v124 = call ptr @vq_f0(i32 %b0v122, ptr %b0v123)
  %b0v125 = call ptr @vastitas_int_add_v1(ptr %b0v90, ptr %b0v124)
  %b0v126 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_126)
  %b0v127 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v126)
  %b0v128 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p32, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v127)
  %b0v129 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_129)
  %b0v130 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v129)
  %b0v131 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p32, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v130)
  %b0v132 = and i32 %b0v128, %b0v131
  %b0v133 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_133)
  %b0v134 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v133)
  %b0v135 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p32, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v134)
  %b0v136 = and i32 %b0v132, %b0v135
  %b0v137 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_137)
  %b0v138 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v137)
  %b0v139 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p32, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v138)
  %b0v140 = and i32 %b0v136, %b0v139
  %b0v141 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_141)
  %b0v142 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v141)
  %b0v143 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p32, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v142)
  %b0v144 = xor i32 %b0v143, 1
  %b0v145 = and i32 %b0v140, %b0v144
  %b0v146 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_146)
  %b0v147 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v146)
  %b0v148 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p32, i32 2, i32 6, ptr %b0v12, i32 6, ptr %b0v147)
  %b0v149 = xor i32 %b0v148, 1
  %b0v150 = and i32 %b0v145, %b0v149
  %b0v151 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_151)
  %b0v152 = call ptr @vq_f0(i32 %b0v150, ptr %b0v151)
  %b0v153 = call ptr @vastitas_int_add_v1(ptr %b0v125, ptr %b0v152)
  %b0v154 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_154)
  %b0v155 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v154)
  %b0v156 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v155)
  %b0v157 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p16, i32 1, i32 6, ptr %b0v156)
  %b0v158 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_158)
  %b0v159 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_159)
  %b0v160 = call i32 @vq_f1(ptr %b0v157, ptr %b0v158, ptr %b0v159)
  %b0v161 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_161)
  %b0v162 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v161)
  %b0v163 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v162)
  %b0v164 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p17, i32 1, i32 6, ptr %b0v163)
  %b0v165 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_165)
  %b0v166 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_166)
  %b0v167 = call i32 @vq_f1(ptr %b0v164, ptr %b0v165, ptr %b0v166)
  %b0v168 = and i32 %b0v160, %b0v167
  %b0v169 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_169)
  %b0v170 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v169)
  %b0v171 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v170)
  %b0v172 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p16, i32 1, i32 6, ptr %b0v171)
  %b0v173 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_173)
  %b0v174 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_174)
  %b0v175 = call i32 @vq_f1(ptr %b0v172, ptr %b0v173, ptr %b0v174)
  %b0v176 = and i32 %b0v168, %b0v175
  %b0v177 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_177)
  %b0v178 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v177)
  %b0v179 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v178)
  %b0v180 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p17, i32 1, i32 6, ptr %b0v179)
  %b0v181 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_181)
  %b0v182 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_182)
  %b0v183 = call i32 @vq_f1(ptr %b0v180, ptr %b0v181, ptr %b0v182)
  %b0v184 = and i32 %b0v176, %b0v183
  %b0v185 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_185)
  %b0v186 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v185)
  %b0v187 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v186)
  %b0v188 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_188)
  %b0v189 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v188)
  %b0v190 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v189)
  %b0v191 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p21, i32 1, i32 6, ptr %b0v190)
  %b0v192 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p20, i32 2, i32 6, ptr %b0v187, i32 6, ptr %b0v191)
  %b0v193 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_193)
  %b0v194 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_194)
  %b0v195 = call i32 @vq_f1(ptr %b0v192, ptr %b0v193, ptr %b0v194)
  %b0v196 = and i32 %b0v184, %b0v195
  %b0v197 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_197)
  %b0v198 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v197)
  %b0v199 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v198)
  %b0v200 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_200)
  %b0v201 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_201)
  %b0v202 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 3, i32 6, ptr %b0v6, i32 0, ptr %b0v200, i32 0, ptr %b0v201)
  %b0v203 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v199, i32 6, ptr %b0v202)
  %b0v204 = and i32 %b0v196, %b0v203
  %b0v205 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_205)
  %b0v206 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v205)
  %b0v207 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v206)
  %b0v208 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_208)
  %b0v209 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_209)
  %b0v210 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p14, i32 3, i32 6, ptr %b0v6, i32 0, ptr %b0v208, i32 0, ptr %b0v209)
  %b0v211 = call i32 (ptr, i32, ...) @vastitas_primitive_bool_v1(ptr @p18, i32 2, i32 6, ptr %b0v207, i32 6, ptr %b0v210)
  %b0v212 = and i32 %b0v204, %b0v211
  %b0v213 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_213)
  %b0v214 = call ptr @vq_f0(i32 %b0v212, ptr %b0v213)
  %b0v215 = call ptr @vastitas_int_add_v1(ptr %b0v153, ptr %b0v214)
  %b0v216 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_216)
  %b0v217 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v216)
  %b0v218 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p34, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v217)
  %b0v219 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_219)
  %b0v220 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_220)
  %b0v221 = call i32 @vq_f1(ptr %b0v218, ptr %b0v219, ptr %b0v220)
  %b0v222 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_222)
  %b0v223 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v222)
  %b0v224 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p35, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v223)
  %b0v225 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_225)
  %b0v226 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_226)
  %b0v227 = call i32 @vq_f1(ptr %b0v224, ptr %b0v225, ptr %b0v226)
  %b0v228 = and i32 %b0v221, %b0v227
  %b0v229 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_229)
  %b0v230 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v229)
  %b0v231 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p36, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v230)
  %b0v232 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_232)
  %b0v233 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_233)
  %b0v234 = call i32 @vq_f1(ptr %b0v231, ptr %b0v232, ptr %b0v233)
  %b0v235 = and i32 %b0v228, %b0v234
  %b0v236 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_236)
  %b0v237 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v236)
  %b0v238 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p34, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v237)
  %b0v239 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_239)
  %b0v240 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_240)
  %b0v241 = call i32 @vq_f1(ptr %b0v238, ptr %b0v239, ptr %b0v240)
  %b0v242 = and i32 %b0v235, %b0v241
  %b0v243 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_243)
  %b0v244 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v243)
  %b0v245 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p35, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v244)
  %b0v246 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_246)
  %b0v247 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_247)
  %b0v248 = call i32 @vq_f1(ptr %b0v245, ptr %b0v246, ptr %b0v247)
  %b0v249 = and i32 %b0v242, %b0v248
  %b0v250 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_250)
  %b0v251 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v250)
  %b0v252 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p36, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v251)
  %b0v253 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_253)
  %b0v254 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_254)
  %b0v255 = call i32 @vq_f1(ptr %b0v252, ptr %b0v253, ptr %b0v254)
  %b0v256 = and i32 %b0v249, %b0v255
  %b0v257 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_257)
  %b0v258 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v257)
  %b0v259 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p34, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v258)
  %b0v260 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_260)
  %b0v261 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_261)
  %b0v262 = call i32 @vq_f1(ptr %b0v259, ptr %b0v260, ptr %b0v261)
  %b0v263 = and i32 %b0v256, %b0v262
  %b0v264 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_264)
  %b0v265 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v264)
  %b0v266 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p36, i32 2, i32 6, ptr %b0v6, i32 6, ptr %b0v265)
  %b0v267 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_267)
  %b0v268 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_268)
  %b0v269 = call i32 @vq_f1(ptr %b0v266, ptr %b0v267, ptr %b0v268)
  %b0v270 = and i32 %b0v263, %b0v269
  %b0v271 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_271)
  %b0v272 = call ptr @vq_f0(i32 %b0v270, ptr %b0v271)
  %b0v273 = call ptr @vastitas_int_add_v1(ptr %b0v215, ptr %b0v272)
  %b0v274 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_274)
  %b0v275 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v274)
  %b0v276 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v275)
  %b0v277 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p16, i32 1, i32 6, ptr %b0v276)
  %b0v278 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_278)
  %b0v279 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_279)
  %b0v280 = call i32 @vq_f1(ptr %b0v277, ptr %b0v278, ptr %b0v279)
  %b0v281 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_281)
  %b0v282 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v281)
  %b0v283 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p33, i32 2, i32 6, ptr %b0v12, i32 6, ptr %b0v282)
  %b0v284 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p16, i32 1, i32 6, ptr %b0v283)
  %b0v285 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_285)
  %b0v286 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_286)
  %b0v287 = call i32 @vq_f1(ptr %b0v284, ptr %b0v285, ptr %b0v286)
  %b0v288 = and i32 %b0v280, %b0v287
  %b0v289 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_289)
  %b0v290 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v289)
  %b0v291 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p35, i32 2, i32 6, ptr %b0v3, i32 6, ptr %b0v290)
  %b0v292 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_292)
  %b0v293 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_293)
  %b0v294 = call i32 @vq_f1(ptr %b0v291, ptr %b0v292, ptr %b0v293)
  %b0v295 = and i32 %b0v288, %b0v294
  %b0v296 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_296)
  %b0v297 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p11, i32 1, i32 0, ptr %b0v296)
  %b0v298 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p34, i32 2, i32 6, ptr %b0v12, i32 6, ptr %b0v297)
  %b0v299 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_299)
  %b0v300 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_300)
  %b0v301 = call i32 @vq_f1(ptr %b0v298, ptr %b0v299, ptr %b0v300)
  %b0v302 = and i32 %b0v295, %b0v301
  %b0v303 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_303)
  %b0v304 = call ptr @vq_f0(i32 %b0v302, ptr %b0v303)
  %b0v305 = call ptr @vastitas_int_add_v1(ptr %b0v273, ptr %b0v304)
  %b0v306 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p37, i32 1, i32 6, ptr %b0v3)
  %b0v307 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_307)
  %b0v308 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_308)
  %b0v309 = call i32 @vq_f1(ptr %b0v306, ptr %b0v307, ptr %b0v308)
  %b0v310 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p37, i32 1, i32 6, ptr %b0v6)
  %b0v311 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_311)
  %b0v312 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_312)
  %b0v313 = call i32 @vq_f1(ptr %b0v310, ptr %b0v311, ptr %b0v312)
  %b0v314 = and i32 %b0v309, %b0v313
  %b0v315 = call ptr (ptr, i32, ...) @vastitas_primitive_pair_v1(ptr @p37, i32 1, i32 6, ptr %b0v12)
  %b0v316 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_316)
  %b0v317 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_317)
  %b0v318 = call i32 @vq_f1(ptr %b0v315, ptr %b0v316, ptr %b0v317)
  %b0v319 = and i32 %b0v314, %b0v318
  %b0v320 = call ptr @vastitas_int_decimal_v1(ptr @c2_0_320)
  %b0v321 = call ptr @vq_f0(i32 %b0v319, ptr %b0v320)
  %b0v322 = call ptr @vastitas_int_add_v1(ptr %b0v305, ptr %b0v321)
  br label %e0_1
e0_1:
  call void @vastitas_retain_v1(ptr %b0v322)
  call void @vastitas_release_v1(ptr %b0v321)
  call void @vastitas_release_v1(ptr %b0v320)
  call void @vastitas_release_v1(ptr %b0v317)
  call void @vastitas_release_v1(ptr %b0v316)
  call void @vastitas_release_v1(ptr %b0v315)
  call void @vastitas_release_v1(ptr %b0v312)
  call void @vastitas_release_v1(ptr %b0v311)
  call void @vastitas_release_v1(ptr %b0v310)
  call void @vastitas_release_v1(ptr %b0v308)
  call void @vastitas_release_v1(ptr %b0v307)
  call void @vastitas_release_v1(ptr %b0v306)
  call void @vastitas_release_v1(ptr %b0v305)
  call void @vastitas_release_v1(ptr %b0v304)
  call void @vastitas_release_v1(ptr %b0v303)
  call void @vastitas_release_v1(ptr %b0v300)
  call void @vastitas_release_v1(ptr %b0v299)
  call void @vastitas_release_v1(ptr %b0v298)
  call void @vastitas_release_v1(ptr %b0v297)
  call void @vastitas_release_v1(ptr %b0v296)
  call void @vastitas_release_v1(ptr %b0v293)
  call void @vastitas_release_v1(ptr %b0v292)
  call void @vastitas_release_v1(ptr %b0v291)
  call void @vastitas_release_v1(ptr %b0v290)
  call void @vastitas_release_v1(ptr %b0v289)
  call void @vastitas_release_v1(ptr %b0v286)
  call void @vastitas_release_v1(ptr %b0v285)
  call void @vastitas_release_v1(ptr %b0v284)
  call void @vastitas_release_v1(ptr %b0v283)
  call void @vastitas_release_v1(ptr %b0v282)
  call void @vastitas_release_v1(ptr %b0v281)
  call void @vastitas_release_v1(ptr %b0v279)
  call void @vastitas_release_v1(ptr %b0v278)
  call void @vastitas_release_v1(ptr %b0v277)
  call void @vastitas_release_v1(ptr %b0v276)
  call void @vastitas_release_v1(ptr %b0v275)
  call void @vastitas_release_v1(ptr %b0v274)
  call void @vastitas_release_v1(ptr %b0v273)
  call void @vastitas_release_v1(ptr %b0v272)
  call void @vastitas_release_v1(ptr %b0v271)
  call void @vastitas_release_v1(ptr %b0v268)
  call void @vastitas_release_v1(ptr %b0v267)
  call void @vastitas_release_v1(ptr %b0v266)
  call void @vastitas_release_v1(ptr %b0v265)
  call void @vastitas_release_v1(ptr %b0v264)
  call void @vastitas_release_v1(ptr %b0v261)
  call void @vastitas_release_v1(ptr %b0v260)
  call void @vastitas_release_v1(ptr %b0v259)
  call void @vastitas_release_v1(ptr %b0v258)
  call void @vastitas_release_v1(ptr %b0v257)
  call void @vastitas_release_v1(ptr %b0v254)
  call void @vastitas_release_v1(ptr %b0v253)
  call void @vastitas_release_v1(ptr %b0v252)
  call void @vastitas_release_v1(ptr %b0v251)
  call void @vastitas_release_v1(ptr %b0v250)
  call void @vastitas_release_v1(ptr %b0v247)
  call void @vastitas_release_v1(ptr %b0v246)
  call void @vastitas_release_v1(ptr %b0v245)
  call void @vastitas_release_v1(ptr %b0v244)
  call void @vastitas_release_v1(ptr %b0v243)
  call void @vastitas_release_v1(ptr %b0v240)
  call void @vastitas_release_v1(ptr %b0v239)
  call void @vastitas_release_v1(ptr %b0v238)
  call void @vastitas_release_v1(ptr %b0v237)
  call void @vastitas_release_v1(ptr %b0v236)
  call void @vastitas_release_v1(ptr %b0v233)
  call void @vastitas_release_v1(ptr %b0v232)
  call void @vastitas_release_v1(ptr %b0v231)
  call void @vastitas_release_v1(ptr %b0v230)
  call void @vastitas_release_v1(ptr %b0v229)
  call void @vastitas_release_v1(ptr %b0v226)
  call void @vastitas_release_v1(ptr %b0v225)
  call void @vastitas_release_v1(ptr %b0v224)
  call void @vastitas_release_v1(ptr %b0v223)
  call void @vastitas_release_v1(ptr %b0v222)
  call void @vastitas_release_v1(ptr %b0v220)
  call void @vastitas_release_v1(ptr %b0v219)
  call void @vastitas_release_v1(ptr %b0v218)
  call void @vastitas_release_v1(ptr %b0v217)
  call void @vastitas_release_v1(ptr %b0v216)
  call void @vastitas_release_v1(ptr %b0v215)
  call void @vastitas_release_v1(ptr %b0v214)
  call void @vastitas_release_v1(ptr %b0v213)
  call void @vastitas_release_v1(ptr %b0v210)
  call void @vastitas_release_v1(ptr %b0v209)
  call void @vastitas_release_v1(ptr %b0v208)
  call void @vastitas_release_v1(ptr %b0v207)
  call void @vastitas_release_v1(ptr %b0v206)
  call void @vastitas_release_v1(ptr %b0v205)
  call void @vastitas_release_v1(ptr %b0v202)
  call void @vastitas_release_v1(ptr %b0v201)
  call void @vastitas_release_v1(ptr %b0v200)
  call void @vastitas_release_v1(ptr %b0v199)
  call void @vastitas_release_v1(ptr %b0v198)
  call void @vastitas_release_v1(ptr %b0v197)
  call void @vastitas_release_v1(ptr %b0v194)
  call void @vastitas_release_v1(ptr %b0v193)
  call void @vastitas_release_v1(ptr %b0v192)
  call void @vastitas_release_v1(ptr %b0v191)
  call void @vastitas_release_v1(ptr %b0v190)
  call void @vastitas_release_v1(ptr %b0v189)
  call void @vastitas_release_v1(ptr %b0v188)
  call void @vastitas_release_v1(ptr %b0v187)
  call void @vastitas_release_v1(ptr %b0v186)
  call void @vastitas_release_v1(ptr %b0v185)
  call void @vastitas_release_v1(ptr %b0v182)
  call void @vastitas_release_v1(ptr %b0v181)
  call void @vastitas_release_v1(ptr %b0v180)
  call void @vastitas_release_v1(ptr %b0v179)
  call void @vastitas_release_v1(ptr %b0v178)
  call void @vastitas_release_v1(ptr %b0v177)
  call void @vastitas_release_v1(ptr %b0v174)
  call void @vastitas_release_v1(ptr %b0v173)
  call void @vastitas_release_v1(ptr %b0v172)
  call void @vastitas_release_v1(ptr %b0v171)
  call void @vastitas_release_v1(ptr %b0v170)
  call void @vastitas_release_v1(ptr %b0v169)
  call void @vastitas_release_v1(ptr %b0v166)
  call void @vastitas_release_v1(ptr %b0v165)
  call void @vastitas_release_v1(ptr %b0v164)
  call void @vastitas_release_v1(ptr %b0v163)
  call void @vastitas_release_v1(ptr %b0v162)
  call void @vastitas_release_v1(ptr %b0v161)
  call void @vastitas_release_v1(ptr %b0v159)
  call void @vastitas_release_v1(ptr %b0v158)
  call void @vastitas_release_v1(ptr %b0v157)
  call void @vastitas_release_v1(ptr %b0v156)
  call void @vastitas_release_v1(ptr %b0v155)
  call void @vastitas_release_v1(ptr %b0v154)
  call void @vastitas_release_v1(ptr %b0v153)
  call void @vastitas_release_v1(ptr %b0v152)
  call void @vastitas_release_v1(ptr %b0v151)
  call void @vastitas_release_v1(ptr %b0v147)
  call void @vastitas_release_v1(ptr %b0v146)
  call void @vastitas_release_v1(ptr %b0v142)
  call void @vastitas_release_v1(ptr %b0v141)
  call void @vastitas_release_v1(ptr %b0v138)
  call void @vastitas_release_v1(ptr %b0v137)
  call void @vastitas_release_v1(ptr %b0v134)
  call void @vastitas_release_v1(ptr %b0v133)
  call void @vastitas_release_v1(ptr %b0v130)
  call void @vastitas_release_v1(ptr %b0v129)
  call void @vastitas_release_v1(ptr %b0v127)
  call void @vastitas_release_v1(ptr %b0v126)
  call void @vastitas_release_v1(ptr %b0v125)
  call void @vastitas_release_v1(ptr %b0v124)
  call void @vastitas_release_v1(ptr %b0v123)
  call void @vastitas_release_v1(ptr %b0v120)
  call void @vastitas_release_v1(ptr %b0v119)
  call void @vastitas_release_v1(ptr %b0v118)
  call void @vastitas_release_v1(ptr %b0v117)
  call void @vastitas_release_v1(ptr %b0v116)
  call void @vastitas_release_v1(ptr %b0v115)
  call void @vastitas_release_v1(ptr %b0v114)
  call void @vastitas_release_v1(ptr %b0v113)
  call void @vastitas_release_v1(ptr %b0v112)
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
  call void @vastitas_release_v1(ptr %b0v89)
  call void @vastitas_release_v1(ptr %b0v88)
  call void @vastitas_release_v1(ptr %b0v85)
  call void @vastitas_release_v1(ptr %b0v84)
  call void @vastitas_release_v1(ptr %b0v83)
  call void @vastitas_release_v1(ptr %b0v82)
  call void @vastitas_release_v1(ptr %b0v81)
  call void @vastitas_release_v1(ptr %b0v80)
  call void @vastitas_release_v1(ptr %b0v79)
  call void @vastitas_release_v1(ptr %b0v78)
  call void @vastitas_release_v1(ptr %b0v75)
  call void @vastitas_release_v1(ptr %b0v74)
  call void @vastitas_release_v1(ptr %b0v73)
  call void @vastitas_release_v1(ptr %b0v72)
  call void @vastitas_release_v1(ptr %b0v71)
  call void @vastitas_release_v1(ptr %b0v70)
  call void @vastitas_release_v1(ptr %b0v69)
  call void @vastitas_release_v1(ptr %b0v68)
  call void @vastitas_release_v1(ptr %b0v66)
  call void @vastitas_release_v1(ptr %b0v65)
  call void @vastitas_release_v1(ptr %b0v64)
  call void @vastitas_release_v1(ptr %b0v63)
  call void @vastitas_release_v1(ptr %b0v62)
  call void @vastitas_release_v1(ptr %b0v59)
  call void @vastitas_release_v1(ptr %b0v58)
  call void @vastitas_release_v1(ptr %b0v57)
  call void @vastitas_release_v1(ptr %b0v54)
  call void @vastitas_release_v1(ptr %b0v53)
  call void @vastitas_release_v1(ptr %b0v52)
  call void @vastitas_release_v1(ptr %b0v49)
  call void @vastitas_release_v1(ptr %b0v48)
  call void @vastitas_release_v1(ptr %b0v47)
  call void @vastitas_release_v1(ptr %b0v44)
  call void @vastitas_release_v1(ptr %b0v43)
  call void @vastitas_release_v1(ptr %b0v42)
  call void @vastitas_release_v1(ptr %b0v39)
  call void @vastitas_release_v1(ptr %b0v38)
  call void @vastitas_release_v1(ptr %b0v37)
  call void @vastitas_release_v1(ptr %b0v25)
  call void @vastitas_release_v1(ptr %b0v24)
  call void @vastitas_release_v1(ptr %b0v21)
  call void @vastitas_release_v1(ptr %b0v20)
  call void @vastitas_release_v1(ptr %b0v17)
  call void @vastitas_release_v1(ptr %b0v16)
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
  %b1v0 = phi ptr [ %b0v322, %e0_1 ]
  %b1v1 = phi ptr [ %b0v322, %e0_1 ]
  call void @vastitas_print_v1(ptr @show1, i64 8, i32 0, ptr %b1v0, i32 0)
  %b1v2 = call ptr @vastitas_int_decimal_v1(ptr @c2_1_2)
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
  %b2v0 = call ptr @vastitas_int_decimal_v1(ptr @c2_2_0)
  br label %e2_4
e2_4:
  br label %b4
; block ()
b3:
  %b3v0 = call ptr @vastitas_int_decimal_v1(ptr @c2_3_0)
  br label %e3_4
e3_4:
  br label %b4
; block (Int)
b4:
  %b4v0 = phi ptr [ %b2v0, %e2_4 ], [ %b3v0, %e3_4 ]
  ret ptr %b4v0
}
; flow -> Indexed
define internal ptr @vq_f3(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p39, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f4(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p42, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f5(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p45, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f6(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p48, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
; flow -> Indexed
define internal ptr @vq_f7(ptr %b0v0, ptr %b0v1, ptr %b0v2) {
; block (Indexed, Indexed, Indexed)
b0:
  %b0v3 = call ptr (ptr, i32, ...) @vastitas_primitive_indexed_v1(ptr @p51, i32 3, i32 6, ptr %b0v0, i32 6, ptr %b0v1, i32 6, ptr %b0v2)
  ret ptr %b0v3
}
define i32 @main() {
entry:
  call void @vastitas_initialize_primitives_v1()
  %result = call ptr @vq_f2()
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  %final = call i32 @vastitas_output_finish_v1(i32 %status)
  ret i32 %final
}
