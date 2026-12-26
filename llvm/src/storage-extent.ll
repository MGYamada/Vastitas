target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare void @vastitas_initialize_v1()
declare i32 @vastitas_exit_status_v1(ptr)
declare void @vastitas_retain_v1(ptr)
declare void @vastitas_release_v1(ptr)
declare ptr @vastitas_nat_decimal_v1(ptr)
declare ptr @vastitas_nat_to_int_v1(ptr)
declare ptr @vastitas_int_decimal_v1(ptr)
declare i32 @vastitas_int_le_v1(ptr, ptr)
declare i32 @vastitas_int_eq_v1(ptr, ptr)
declare ptr @vastitas_int_sub_v1(ptr, ptr)
declare ptr @vastitas_int_mul_v1(ptr, ptr)
declare ptr @vastitas_int_add_v1(ptr, ptr)
declare ptr @vq_storage_new(i64)
declare void @vstorage_delete(ptr)
declare i64 @vastitas_extent_v1(ptr)
declare void @vq_storage_refuse(i32)
declare i32 @vq_storage_allocate(ptr, i64, i64, i64)
declare i32 @vq_storage_drop(ptr, i64)
declare i32 @vq_storage_fill(ptr, i64, i64, i64, i64, i64, i64, i64, i64, i64)
declare i32 @vq_storage_expect(ptr, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, ptr)
; flow -> Int
@c0_0_0 = private constant [2 x i8] c"2\00"
@c0_0_2 = private constant [2 x i8] c"0\00"
@c0_0_4 = private constant [20 x i8] c"9223372036854775807\00"
@c0_2_1 = private constant [11 x i8] c"2147483647\00"
@c0_2_3 = private constant [2 x i8] c"2\00"
@c0_2_5 = private constant [2 x i8] c"0\00"
@c0_2_7 = private constant [2 x i8] c"2\00"
@c0_2_8 = private constant [2 x i8] c"1\00"
@c0_2_10 = private constant [2 x i8] c"2\00"
@c0_2_13 = private constant [2 x i8] c"4\00"
@c0_6_1 = private constant [2 x i8] c"2\00"
@c0_10_0 = private constant [2 x i8] c"0\00"
@vq_at8 = private constant [13 x i8] c"11:5 in main\00"
define internal ptr @vq_f0(ptr %arena) {
; block ()
b0:
  %b0v0 = call ptr @vastitas_nat_decimal_v1(ptr @c0_0_0)
  %b0v1 = call ptr @vastitas_nat_to_int_v1(ptr %b0v0)
  %b0v2 = call ptr @vastitas_int_decimal_v1(ptr @c0_0_2)
  %b0v3 = call i32 @vastitas_int_le_v1(ptr %b0v2, ptr %b0v1)
  %b0v4 = call ptr @vastitas_int_decimal_v1(ptr @c0_0_4)
  %b0v5 = call i32 @vastitas_int_le_v1(ptr %b0v1, ptr %b0v4)
  %b0v6 = and i32 %b0v3, %b0v5
  %cond0 = icmp ne i32 %b0v6, 0
  br i1 %cond0, label %e0_2, label %e0_1
e0_2:
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v0)
  br label %b2
e0_1:
  call void @vastitas_release_v1(ptr %b0v4)
  call void @vastitas_release_v1(ptr %b0v2)
  call void @vastitas_release_v1(ptr %b0v1)
  call void @vastitas_release_v1(ptr %b0v0)
  br label %b1
; block ()
b1:
  call void @vq_storage_refuse(i32 0)
  ret ptr null
; block (Int)
b2:
  %b2v0 = phi ptr [ %b0v1, %e0_2 ]
  %b2v1 = call ptr @vastitas_int_decimal_v1(ptr @c0_2_1)
  %b2v2 = call i32 @vastitas_int_le_v1(ptr %b2v0, ptr %b2v1)
  %b2v3 = call ptr @vastitas_int_decimal_v1(ptr @c0_2_3)
  %b2v4 = call i32 @vastitas_int_le_v1(ptr %b2v0, ptr %b2v3)
  %b2v5 = call ptr @vastitas_int_decimal_v1(ptr @c0_2_5)
  %b2v6 = call i32 @vastitas_int_eq_v1(ptr %b2v0, ptr %b2v5)
  %b2v7 = call ptr @vastitas_int_decimal_v1(ptr @c0_2_7)
  %b2v8 = call ptr @vastitas_int_decimal_v1(ptr @c0_2_8)
  %b2v9 = call ptr @vastitas_int_sub_v1(ptr %b2v7, ptr %b2v8)
  %b2v10 = call ptr @vastitas_int_decimal_v1(ptr @c0_2_10)
  %b2v11 = call ptr @vastitas_int_mul_v1(ptr %b2v9, ptr %b2v10)
  %b2v12 = call ptr @vastitas_int_add_v1(ptr %b2v11, ptr %b2v0)
  %b2v13 = call ptr @vastitas_int_decimal_v1(ptr @c0_2_13)
  %b2v14 = call i32 @vastitas_int_le_v1(ptr %b2v12, ptr %b2v13)
  %b2v15 = or i32 %b2v6, %b2v14
  %b2v16 = and i32 %b2v4, %b2v15
  %b2v17 = and i32 %b2v2, %b2v16
  %cond2 = icmp ne i32 %b2v17, 0
  br i1 %cond2, label %e2_4, label %e2_3
e2_4:
  call void @vastitas_release_v1(ptr %b2v13)
  call void @vastitas_release_v1(ptr %b2v12)
  call void @vastitas_release_v1(ptr %b2v11)
  call void @vastitas_release_v1(ptr %b2v10)
  call void @vastitas_release_v1(ptr %b2v9)
  call void @vastitas_release_v1(ptr %b2v8)
  call void @vastitas_release_v1(ptr %b2v7)
  call void @vastitas_release_v1(ptr %b2v5)
  call void @vastitas_release_v1(ptr %b2v3)
  call void @vastitas_release_v1(ptr %b2v1)
  br label %b4
e2_3:
  call void @vastitas_release_v1(ptr %b2v13)
  call void @vastitas_release_v1(ptr %b2v12)
  call void @vastitas_release_v1(ptr %b2v11)
  call void @vastitas_release_v1(ptr %b2v10)
  call void @vastitas_release_v1(ptr %b2v9)
  call void @vastitas_release_v1(ptr %b2v8)
  call void @vastitas_release_v1(ptr %b2v7)
  call void @vastitas_release_v1(ptr %b2v5)
  call void @vastitas_release_v1(ptr %b2v3)
  call void @vastitas_release_v1(ptr %b2v1)
  call void @vastitas_release_v1(ptr %b2v0)
  br label %b3
; block ()
b3:
  call void @vq_storage_refuse(i32 1)
  ret ptr null
; block (Int)
b4:
  %b4v0 = phi ptr [ %b2v0, %e2_4 ]
  %status4 = call i32 @vq_storage_allocate(ptr %arena, i64 0, i64 0, i64 4)
  %done4 = icmp eq i32 %status4, 0
  br i1 %done4, label %e4_5, label %e4_11
e4_5:
  br label %b5
e4_11:
  call void @vastitas_release_v1(ptr %b4v0)
  br label %b11
; block (Int)
b5:
  %b5v0 = phi ptr [ %b4v0, %e4_5 ]
  %extent5_0 = call i64 @vastitas_extent_v1(ptr %b5v0)
  %status5 = call i32 @vq_storage_fill(ptr %arena, i64 0, i64 0, i64 %extent5_0, i64 2, i64 2, i64 0, i64 0, i64 4607182418800017408, i64 0)
  %done5 = icmp eq i32 %status5, 0
  br i1 %done5, label %e5_6, label %e5_11
e5_6:
  br label %b6
e5_11:
  call void @vastitas_release_v1(ptr %b5v0)
  br label %b11
; block (Int)
b6:
  %b6v0 = phi ptr [ %b5v0, %e5_6 ]
  %b6v1 = call ptr @vastitas_int_decimal_v1(ptr @c0_6_1)
  %b6v2 = call i32 @vastitas_int_le_v1(ptr %b6v1, ptr %b6v0)
  %cond6 = icmp ne i32 %b6v2, 0
  br i1 %cond6, label %e6_8, label %e6_7
e6_8:
  call void @vastitas_release_v1(ptr %b6v1)
  br label %b8
e6_7:
  call void @vastitas_release_v1(ptr %b6v1)
  call void @vastitas_release_v1(ptr %b6v0)
  br label %b7
; block ()
b7:
  call void @vq_storage_refuse(i32 1)
  ret ptr null
; block (Int)
b8:
  %b8v0 = phi ptr [ %b6v0, %e6_8 ]
  %extent8_0 = call i64 @vastitas_extent_v1(ptr %b8v0)
  %status8 = call i32 @vq_storage_expect(ptr %arena, i64 0, i64 0, i64 %extent8_0, i64 2, i64 2, i64 0, i64 1, i64 1, i64 0, i64 4607182418800017408, i64 0, ptr @vq_at8)
  %done8 = icmp eq i32 %status8, 0
  br i1 %done8, label %e8_9, label %e8_11
e8_9:
  call void @vastitas_release_v1(ptr %b8v0)
  br label %b9
e8_11:
  call void @vastitas_release_v1(ptr %b8v0)
  br label %b11
; block ()
b9:
  %status9 = call i32 @vq_storage_drop(ptr %arena, i64 0)
  %done9 = icmp eq i32 %status9, 0
  br i1 %done9, label %e9_10, label %e9_11
e9_10:
  br label %b10
e9_11:
  br label %b11
; block ()
b10:
  %b10v0 = call ptr @vastitas_int_decimal_v1(ptr @c0_10_0)
  ret ptr %b10v0
; block ()
b11:
  ret ptr null
}
define i32 @main() {
entry:
  call void @vastitas_initialize_v1()
  %arena = call ptr @vq_storage_new(i64 9223372036854775807)
  %created = icmp ne ptr %arena, null
  br i1 %created, label %run, label %failed
run:
  %result = call ptr @vq_f0(ptr %arena)
  call void @vstorage_delete(ptr %arena)
  %done = icmp ne ptr %result, null
  br i1 %done, label %exit, label %failed
exit:
  %status = call i32 @vastitas_exit_status_v1(ptr %result)
  ret i32 %status
failed:
  ret i32 1
}
