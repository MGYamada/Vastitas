import VastitasKernel.JsonDecode

/-! The structural string readers of the wire decoders, which the kernel can
evaluate (#1039), agree with the library functions they replace. The checks
run in the interpreter, over every string of up to six characters from an
alphabet with `:`, an ASCII letter and a multibyte letter, and over every
digit string of up to four digits and some longer ones. -/
namespace VastitasKernel.JsonDecodeRegression
open JsonDecode

-- Both evaluation paths must still reject the first unknown key in map
-- order, independent of the order in which the object was built (#1069).
private def keys := Lean.Json.mkObj [("z", .null), ("a", .null), ("m", .null)]

#guard (fields keys ["z", "m", "a"]).isOk
#guard match fields keys ["a"] with
  | .error e => e == "unknown protocol field 'm'"
  | .ok _ => false

theorem fields_kernel : fields keys ["a"] = .error "unknown protocol field 'm'" := by rfl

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

theorem decimal_halves_kernel :
    decimalNat? "00012345678901234567890000000000000000001" = some 12345678901234567890000000000000000001 :=
  by decide +kernel

#guard ([17, 18, 19, 35, 36, 37, 63, 64, 65, 255, 256, 257, 4096] : List Nat).all fun n =>
  let digits := String.ofList ((List.range n).map fun i => Char.ofNat (48 + (i * 7) % 10))
  decimalNat? digits == digits.toNat? && decimalInt? ("-" ++ digits) == digits.toNat?.map (fun v => -(v : Int))

end VastitasKernel.JsonDecodeRegression
