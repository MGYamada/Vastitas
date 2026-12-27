import stdlib.proofs.UTF8

namespace Vastitas.UTF8.Tests

-- Overlong, isolated continuation, misplaced continuation, truncated,
-- surrogate and above the scalar range.
#guard (#[#[0xc0, 0xaf], #[0x80], #[0xe3, 0x41, 0x82], #[0xe3, 0x81],
  #[0xed, 0xa0, 0x80], #[0xf4, 0x90, 0x80, 0x80]] : Array (Array UInt8)).all
    fun bytes => !decide (WellFormed ⟨bytes⟩)

-- U+0378, U+FEFF, U+FFFF and U+10FFFF.
#guard (decode ⟨#[0xcd, 0xb8, 0xef, 0xbb, 0xbf, 0xef, 0xbf, 0xbf, 0xf4, 0x8f, 0xbf, 0xbf]⟩).map
  (List.map Char.toNat) == some [0x378, 0xfeff, 0xffff, 0x10ffff]

#guard encodeAll ['A', 'あ'] == ⟨#[0x41, 0xe3, 0x81, 0x82]⟩
#guard ([0,1,2,3,4,5].filter fun i => decide (Boundary "Aあ".toUTF8 i)) == [0,1,4]
#guard ¬ WellFormed ("Aあ".toUTF8.extract 1 3)
#guard decode ("Aあ".toUTF8.extract 1 4) == some ['あ']
#guard decode ("Aあ".toUTF8.extract 1 1) == some []

end Vastitas.UTF8.Tests
