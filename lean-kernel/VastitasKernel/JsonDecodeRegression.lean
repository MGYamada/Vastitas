import VastitasKernel.JsonDecode

/-! The structural string readers of the wire decoders, which the kernel can
evaluate (#1039), agree with the library functions they replace. The checks
run in the interpreter, over every string of up to six characters from an
alphabet with `:`, an ASCII letter and a multibyte letter, and over every
digit string of up to four digits and some longer ones. -/
namespace VastitasKernel.JsonDecodeRegression
open JsonDecode

private def strings : Nat → List String
  | 0 => [""]
  | n + 1 => strings n ++ ((strings n).filter (·.length == n)).flatMap fun s => [':', 'a', 'é'].map (s.push ·)

#guard (strings 6).length == 1093
#guard (strings 6).all fun s => splitPath s == s.splitOn "::"

private def digitStrings : Nat → List String
  | 0 => [""]
  | n + 1 => digitStrings n ++ ((digitStrings n).filter (·.length == n)).flatMap fun s =>
      ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'].map (s.push ·)

#guard (digitStrings 4).length == 11111
#guard (digitStrings 4).all fun s => s.isEmpty || some (digitsValue s.toList) == s.toNat?
#guard ["00012", "1234567890123456789012345678901234567890", "18446744073709551616"].all
  fun s => some (digitsValue s.toList) == s.toNat?
#guard decimalNat? "" == none && decimalNat? "1_000" == none && decimalNat? "-1" == none
#guard decimalNat? "007" == some 7 && decimalInt? "-12" == some (-12)

/-- The kernel evaluates both readers. -/
theorem splitPath_kernel : splitPath "self::scheme::Affine" = ["self", "scheme", "Affine"] := by decide +kernel
theorem decimalNat_kernel : decimalNat? "4096" = some 4096 := by decide +kernel

end VastitasKernel.JsonDecodeRegression
