import VastitasKernel.ExactModelSource
import VastitasOracle.ManifestCursor

set_option autoImplicit false

/-! Kernel evaluation of the exact-declaration scan of a request. The request
lists one exact affine declaration with its chart dimension. The kernel scans
the text, reading the dimension's digits through the reader, and erases the
declaration from the request; it rejects a request with another dimension. -/
namespace VastitasOracle.ScanRequest.Regression
open VastitasKernel VastitasKernel.AssemblyText VastitasOracle.ManifestCursor

private def piece0 : Piece 24 :=
  Piece.literal "indexed affine Plane = A" ['i', 'n', 'd', 'e', 'x', 'e', 'd', ' ', 'a', 'f', 'f', 'i', 'n', 'e', ' ', 'P', 'l', 'a', 'n', 'e', ' ', '=', ' ', 'A'] rfl rfl

private def piece1 : Piece 20 :=
  Piece.literal "ffine(CC, 2)[z, w];\n" ['f', 'f', 'i', 'n', 'e', '(', 'C', 'C', ',', ' ', '2', ')', '[', 'z', ',', ' ', 'w', ']', ';', '\n'] rfl rfl

private def plane : Piece 44 := piece0.append piece1

/-- The request entry of `indexed affine Plane = Affine(CC, n)[z, w];`. -/
private def header (n : Nat) : ExactHeader :=
  ⟨"", [], {start := 0, «end» := 43}, false,
    [.ident "affine", .ident "Plane", .punctuation '=', .ident "Affine", .punctuation '(',
      .reference ["CC"] {start := 30, «end» := 32, column := 31}, .punctuation ',', .dimension n,
      .punctuation ')', .punctuation '[', .ident "z", .punctuation ',', .ident "w", .closeList ']' true]⟩

private def request (n : Nat) : SourceChecks := {headers := OffsetTable.empty.insert 0 (header n)}

/-- The scan of the request for dimension 2 finds the declaration and erases it. -/
theorem plane_scanned :
    (match checkExactHeaders plane.text 0 "" [] (request 2) with
      | .ok (_, checks) => checks.headers.isEmpty
      | .error _ => false) = true := by
  unfold checkExactHeaders SourceText.File.ofText
  rw [plane.reader_eq plane.text rfl plane.byteSize]
  decide +kernel

/-- A request for another dimension fails the scan. -/
theorem other_dimension_rejected : (checkExactHeaders plane.text 0 "" [] (request 3)).toBool = false := by
  unfold checkExactHeaders SourceText.File.ofText
  rw [plane.reader_eq plane.text rfl plane.byteSize]
  decide +kernel

end VastitasOracle.ScanRequest.Regression
