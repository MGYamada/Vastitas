import VastitasKernel.LLVM.BinaryTable

open VastitasKernel.LLVM

private def boundary (header : TargetHeader) (h w : BinaryTable.Width) (small : h.val * w.val ≤ 4096) :
    BinaryTable.Module :=
  let ts : List TableSwitch.Tag := (List.range (h.val * w.val)).map fun i => ⟨i % 4096, Nat.mod_lt _ (by decide)⟩
  ⟨header, h, w, ts, by simp [ts], by simpa [ts] using small, false⟩

def main (args : List String) : IO Unit := do
  let module :: options := args | throw (IO.userError "expected binary module")
  let some model := BinaryTable.parse (← IO.FS.readBinFile module).data.toList
    | throw (IO.userError "original module rejected")
  let changed ← match options with
    | "--boundary-dir" :: directory :: rest => do
      for edge in [boundary model.header 3 0 (by decide), boundary model.header 2 3 (by decide),
                   boundary model.header 16 16 (by decide), boundary model.header 32 128 (by decide)] do
        let bytes := BinaryTable.print edge
        unless bytes.length ≤ BinaryTable.maxBytes && BinaryTable.parse bytes == some edge do
          throw (IO.userError "boundary table failed byte round trip")
        IO.FS.writeBinFile (System.FilePath.mk directory / s!"{edge.height.val}x{edge.width.val}.ll") ⟨bytes.toArray⟩
      pure rest
    | rest => pure rest
  for path in changed do
    if (BinaryTable.parse (← IO.FS.readBinFile path).data.toList).isSome then
      throw (IO.userError "modified module accepted")
  let ordinals : List UInt32 := [0,1,2,3,4,5,6,7,0xFFFFFFFF]
  for row in ordinals do
    for col in ordinals do IO.println (BinaryTable.evaluate model row col)
