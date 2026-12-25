target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare ptr @vq_storage_new(i64)
declare void @vstorage_delete(ptr)
declare i32 @vq_storage_allocate(ptr, i64, i64, i64)
declare i32 @vq_storage_drop(ptr, i64)
declare i32 @vq_storage_fill(ptr, i64, i64, i64, i64, i64, i64, i64, i64, i64)
declare i32 @vq_storage_expect(ptr, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, ptr)
declare i32 @vq_storage_gemm(ptr, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64)
; flow -> Status
@vq_at8 = private constant [13 x i8] c"35:5 in main\00"
@vq_at10 = private constant [13 x i8] c"40:5 in main\00"
define internal i32 @vq_f0(ptr %arena) {
; block ()
b0:
  %status0 = call i32 @vq_storage_allocate(ptr %arena, i64 0, i64 0, i64 1)
  %done0 = icmp eq i32 %status0, 0
  br i1 %done0, label %e0_1, label %e0_16
e0_1:
  br label %b1
e0_16:
  br label %b16
; block ()
b1:
  %status1 = call i32 @vq_storage_allocate(ptr %arena, i64 1, i64 0, i64 1)
  %done1 = icmp eq i32 %status1, 0
  br i1 %done1, label %e1_2, label %e1_16
e1_2:
  br label %b2
e1_16:
  br label %b16
; block ()
b2:
  %status2 = call i32 @vq_storage_allocate(ptr %arena, i64 2, i64 0, i64 1)
  %done2 = icmp eq i32 %status2, 0
  br i1 %done2, label %e2_3, label %e2_16
e2_3:
  br label %b3
e2_16:
  br label %b16
; block ()
b3:
  %status3 = call i32 @vq_storage_allocate(ptr %arena, i64 3, i64 0, i64 1)
  %done3 = icmp eq i32 %status3, 0
  br i1 %done3, label %e3_4, label %e3_16
e3_4:
  br label %b4
e3_16:
  br label %b16
; block ()
b4:
  %status4 = call i32 @vq_storage_fill(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 4611686018427387904, i64 0)
  %done4 = icmp eq i32 %status4, 0
  br i1 %done4, label %e4_5, label %e4_16
e4_5:
  br label %b5
e4_16:
  br label %b16
; block ()
b5:
  %status5 = call i32 @vq_storage_fill(ptr %arena, i64 1, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 4613937818241073152, i64 0)
  %done5 = icmp eq i32 %status5, 0
  br i1 %done5, label %e5_6, label %e5_16
e5_6:
  br label %b6
e5_16:
  br label %b16
; block ()
b6:
  %status6 = call i32 @vq_storage_fill(ptr %arena, i64 3, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 4616189618054758400, i64 0)
  %done6 = icmp eq i32 %status6, 0
  br i1 %done6, label %e6_7, label %e6_16
e6_7:
  br label %b7
e6_16:
  br label %b16
; block ()
b7:
  %status7 = call i32 @vq_storage_gemm(ptr %arena, i64 0, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 1, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 2, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 1, i64 0, i64 4602678819172646912, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0)
  %done7 = icmp eq i32 %status7, 0
  br i1 %done7, label %e7_8, label %e7_16
e7_8:
  br label %b8
e7_16:
  br label %b16
; block ()
b8:
  %status8 = call i32 @vq_storage_expect(ptr %arena, i64 2, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 0, i64 0, i64 4613937818241073152, i64 0, ptr @vq_at8)
  %done8 = icmp eq i32 %status8, 0
  br i1 %done8, label %e8_9, label %e8_16
e8_9:
  br label %b9
e8_16:
  br label %b16
; block ()
b9:
  %status9 = call i32 @vq_storage_gemm(ptr %arena, i64 0, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 1, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 2, i64 0, i64 1, i64 1, i64 1, i64 0, i64 1, i64 2, i64 0, i64 0, i64 0, i64 3, i64 0, i64 1, i64 0, i64 4611686018427387904, i64 0, i64 0, i64 0)
  %done9 = icmp eq i32 %status9, 0
  br i1 %done9, label %e9_10, label %e9_16
e9_10:
  br label %b10
e9_16:
  br label %b16
; block ()
b10:
  %status10 = call i32 @vq_storage_expect(ptr %arena, i64 2, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 0, i64 0, i64 4629137466983448576, i64 0, ptr @vq_at10)
  %done10 = icmp eq i32 %status10, 0
  br i1 %done10, label %e10_11, label %e10_16
e10_11:
  br label %b11
e10_16:
  br label %b16
; block ()
b11:
  %status11 = call i32 @vq_storage_drop(ptr %arena, i64 3)
  %done11 = icmp eq i32 %status11, 0
  br i1 %done11, label %e11_12, label %e11_16
e11_12:
  br label %b12
e11_16:
  br label %b16
; block ()
b12:
  %status12 = call i32 @vq_storage_drop(ptr %arena, i64 2)
  %done12 = icmp eq i32 %status12, 0
  br i1 %done12, label %e12_13, label %e12_16
e12_13:
  br label %b13
e12_16:
  br label %b16
; block ()
b13:
  %status13 = call i32 @vq_storage_drop(ptr %arena, i64 1)
  %done13 = icmp eq i32 %status13, 0
  br i1 %done13, label %e13_14, label %e13_16
e13_14:
  br label %b14
e13_16:
  br label %b16
; block ()
b14:
  %status14 = call i32 @vq_storage_drop(ptr %arena, i64 0)
  %done14 = icmp eq i32 %status14, 0
  br i1 %done14, label %e14_15, label %e14_16
e14_15:
  br label %b15
e14_16:
  br label %b16
; block ()
b15:
  %b15v0 = sub i32 0, 0 ; status 0
  ret i32 %b15v0
; block ()
b16:
  ret i32 1
}
define i32 @main() {
entry:
  %arena = call ptr @vq_storage_new(i64 9223372036854775807)
  %created = icmp ne ptr %arena, null
  br i1 %created, label %run, label %failed
run:
  %status = call i32 @vq_f0(ptr %arena)
  call void @vstorage_delete(ptr %arena)
  ret i32 %status
failed:
  ret i32 1
}
