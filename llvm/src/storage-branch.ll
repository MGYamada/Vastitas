target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

declare ptr @vq_storage_new(i64)
declare void @vstorage_delete(ptr)
declare i32 @vq_storage_allocate(ptr, i64, i64, i64)
declare i32 @vq_storage_drop(ptr, i64)
declare i32 @vq_storage_fill(ptr, i64, i64, i64, i64, i64, i64, i64, i64, i64)
declare i32 @vq_storage_expect(ptr, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, ptr)
; flow -> Status
@vq_at14 = private constant [13 x i8] c"15:5 in main\00"
define internal i32 @vq_f0(ptr %arena) {
; block ()
b0:
  %status0 = call i32 @vq_storage_allocate(ptr %arena, i64 0, i64 2, i64 1)
  %done0 = icmp eq i32 %status0, 0
  br i1 %done0, label %e0_1, label %e0_17
e0_1:
  br label %b1
e0_17:
  br label %b17
; block ()
b1:
  %b1v0 = or i32 0, 1
  %cond1 = icmp ne i32 %b1v0, 0
  br i1 %cond1, label %e1_2, label %e1_10
e1_2:
  br label %b2
e1_10:
  br label %b10
; block ()
b2:
  %status2 = call i32 @vq_storage_allocate(ptr %arena, i64 1, i64 2, i64 1)
  %done2 = icmp eq i32 %status2, 0
  br i1 %done2, label %e2_3, label %e2_17
e2_3:
  br label %b3
e2_17:
  br label %b17
; block ()
b3:
  %status3 = call i32 @vq_storage_drop(ptr %arena, i64 1)
  %done3 = icmp eq i32 %status3, 0
  br i1 %done3, label %e3_4, label %e3_17
e3_4:
  br label %b4
e3_17:
  br label %b17
; block ()
b4:
  %b4v0 = or i32 0, 0
  %cond4 = icmp ne i32 %b4v0, 0
  br i1 %cond4, label %e4_5, label %e4_7
e4_5:
  br label %b5
e4_7:
  br label %b7
; block ()
b5:
  %status5 = call i32 @vq_storage_fill(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 2, i64 17, i64 0)
  %done5 = icmp eq i32 %status5, 0
  br i1 %done5, label %e5_6, label %e5_17
e5_6:
  br label %b6
e5_17:
  br label %b17
; block ()
b6:
  br label %e6_9
e6_9:
  br label %b9
; block ()
b7:
  %status7 = call i32 @vq_storage_fill(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 2, i64 42, i64 0)
  %done7 = icmp eq i32 %status7, 0
  br i1 %done7, label %e7_8, label %e7_17
e7_8:
  br label %b8
e7_17:
  br label %b17
; block ()
b8:
  br label %e8_9
e8_9:
  br label %b9
; block ()
b9:
  br label %e9_14
e9_14:
  br label %b14
; block ()
b10:
  %status10 = call i32 @vq_storage_allocate(ptr %arena, i64 2, i64 0, i64 1)
  %done10 = icmp eq i32 %status10, 0
  br i1 %done10, label %e10_11, label %e10_17
e10_11:
  br label %b11
e10_17:
  br label %b17
; block ()
b11:
  %status11 = call i32 @vq_storage_drop(ptr %arena, i64 2)
  %done11 = icmp eq i32 %status11, 0
  br i1 %done11, label %e11_12, label %e11_17
e11_12:
  br label %b12
e11_17:
  br label %b17
; block ()
b12:
  %status12 = call i32 @vq_storage_fill(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 2, i64 7, i64 0)
  %done12 = icmp eq i32 %status12, 0
  br i1 %done12, label %e12_13, label %e12_17
e12_13:
  br label %b13
e12_17:
  br label %b17
; block ()
b13:
  br label %e13_14
e13_14:
  br label %b14
; block ()
b14:
  %status14 = call i32 @vq_storage_expect(ptr %arena, i64 0, i64 0, i64 1, i64 1, i64 1, i64 0, i64 0, i64 0, i64 2, i64 42, i64 0, ptr @vq_at14)
  %done14 = icmp eq i32 %status14, 0
  br i1 %done14, label %e14_15, label %e14_17
e14_15:
  br label %b15
e14_17:
  br label %b17
; block ()
b15:
  %status15 = call i32 @vq_storage_drop(ptr %arena, i64 0)
  %done15 = icmp eq i32 %status15, 0
  br i1 %done15, label %e15_16, label %e15_17
e15_16:
  br label %b16
e15_17:
  br label %b17
; block ()
b16:
  %b16v0 = sub i32 42, 0 ; status 42
  ret i32 %b16v0
; block ()
b17:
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
