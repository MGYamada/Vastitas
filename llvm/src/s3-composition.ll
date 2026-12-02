target triple = "\61\72\6D\36\34\2D\61\70\70\6C\65\2D\64\61\72\77\69\6E\32\37\2E\32\2E\30"
target datalayout = "\65\2D\6D\3A\6F\2D\70\32\37\30\3A\33\32\3A\33\32\2D\70\32\37\31\3A\33\32\3A\33\32\2D\70\32\37\32\3A\36\34\3A\36\34\2D\69\36\34\3A\36\34\2D\69\31\32\38\3A\31\32\38\2D\6E\33\32\3A\36\34\2D\53\31\32\38\2D\46\6E\33\32"

define i32 @vq_lookup2(i32 %row, i32 %col) {
entry:
  %r = icmp ult i32 %row, u0x0006
  %c = icmp ult i32 %col, u0x0006
  %ok = and i1 %r, %c
  br i1 %ok, label %lookup, label %miss
lookup:
  %base = mul i32 %row, u0x0006
  %index = add i32 %base, %col
  %cell = getelementptr i32, ptr @vq_table, i32 %index
  %value = load i32, ptr %cell, align 4
  ret i32 %value
miss:
  ret i32 -1
}

@vq_table = private constant [0036 x i32] [i32 u0x0000, i32 u0x0001, i32 u0x0002, i32 u0x0003, i32 u0x0004, i32 u0x0005, i32 u0x0001, i32 u0x0000, i32 u0x0004, i32 u0x0005, i32 u0x0002, i32 u0x0003, i32 u0x0002, i32 u0x0003, i32 u0x0000, i32 u0x0001, i32 u0x0005, i32 u0x0004, i32 u0x0003, i32 u0x0002, i32 u0x0005, i32 u0x0004, i32 u0x0000, i32 u0x0001, i32 u0x0004, i32 u0x0005, i32 u0x0001, i32 u0x0000, i32 u0x0003, i32 u0x0002, i32 u0x0005, i32 u0x0004, i32 u0x0003, i32 u0x0002, i32 u0x0001, i32 u0x0000], align 4
