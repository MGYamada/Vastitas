import VastitasKernel.ExactModelSource
import VastitasOracle.ManifestCursor

set_option autoImplicit false

/-! Kernel evaluation of the physical exact-declaration scan. The decoder reads
each physical `String` through `Reader.ofString`. `Piece.reader_eq` replaces that
reader by one over certified characters, which the kernel reads at the cost of
the touched pieces. The first text is a fixed snapshot of the standard category
module, which declares no exact geometry. The second is one exact declaration
that an empty request does not list. -/
namespace VastitasOracle.SourceScan.Regression
open VastitasKernel VastitasKernel.AssemblyText VastitasOracle.ManifestCursor

private def categoryPiece0 : Piece 24 :=
  Piece.literal "pub indexed schema Categ" ['p', 'u', 'b', ' ', 'i', 'n', 'd', 'e', 'x', 'e', 'd', ' ', 's', 'c', 'h', 'e', 'm', 'a', ' ', 'C', 'a', 't', 'e', 'g'] rfl rfl

private def categoryPiece1 : Piece 24 :=
  Piece.literal "ory = finite_category;\np" ['o', 'r', 'y', ' ', '=', ' ', 'f', 'i', 'n', 'i', 't', 'e', '_', 'c', 'a', 't', 'e', 'g', 'o', 'r', 'y', ';', '\n', 'p'] rfl rfl

private def categoryPiece2 : Piece 24 :=
  Piece.literal "ub indexed schema Functo" ['u', 'b', ' ', 'i', 'n', 'd', 'e', 'x', 'e', 'd', ' ', 's', 'c', 'h', 'e', 'm', 'a', ' ', 'F', 'u', 'n', 'c', 't', 'o'] rfl rfl

private def categoryPiece3 : Piece 24 :=
  Piece.literal "r = finite_functor;\npub " ['r', ' ', '=', ' ', 'f', 'i', 'n', 'i', 't', 'e', '_', 'f', 'u', 'n', 'c', 't', 'o', 'r', ';', '\n', 'p', 'u', 'b', ' '] rfl rfl

private def categoryPiece4 : Piece 24 :=
  Piece.literal "indexed schema Iso = fin" ['i', 'n', 'd', 'e', 'x', 'e', 'd', ' ', 's', 'c', 'h', 'e', 'm', 'a', ' ', 'I', 's', 'o', ' ', '=', ' ', 'f', 'i', 'n'] rfl rfl

private def categoryPiece5 : Piece 24 :=
  Piece.literal "ite_iso;\npub indexed sch" ['i', 't', 'e', '_', 'i', 's', 'o', ';', '\n', 'p', 'u', 'b', ' ', 'i', 'n', 'd', 'e', 'x', 'e', 'd', ' ', 's', 'c', 'h'] rfl rfl

private def categoryPiece6 : Piece 24 :=
  Piece.literal "ema NatTrans = finite_na" ['e', 'm', 'a', ' ', 'N', 'a', 't', 'T', 'r', 'a', 'n', 's', ' ', '=', ' ', 'f', 'i', 'n', 'i', 't', 'e', '_', 'n', 'a'] rfl rfl

private def categoryPiece7 : Piece 24 :=
  Piece.literal "t_trans;\npub indexed sch" ['t', '_', 't', 'r', 'a', 'n', 's', ';', '\n', 'p', 'u', 'b', ' ', 'i', 'n', 'd', 'e', 'x', 'e', 'd', ' ', 's', 'c', 'h'] rfl rfl

private def categoryPiece8 : Piece 24 :=
  Piece.literal "ema Monad = finite_monad" ['e', 'm', 'a', ' ', 'M', 'o', 'n', 'a', 'd', ' ', '=', ' ', 'f', 'i', 'n', 'i', 't', 'e', '_', 'm', 'o', 'n', 'a', 'd'] rfl rfl

private def categoryPiece9 : Piece 24 :=
  Piece.literal ";\n\npub fn identity<C: Ca" [';', '\n', '\n', 'p', 'u', 'b', ' ', 'f', 'n', ' ', 'i', 'd', 'e', 'n', 't', 'i', 't', 'y', '<', 'C', ':', ' ', 'C', 'a'] rfl rfl

private def categoryPiece10 : Piece 24 :=
  Piece.literal "tegory, X: Obj<C>>() -> " ['t', 'e', 'g', 'o', 'r', 'y', ',', ' ', 'X', ':', ' ', 'O', 'b', 'j', '<', 'C', '>', '>', '(', ')', ' ', '-', '>', ' '] rfl rfl

private def categoryPiece11 : Piece 24 :=
  Piece.literal "Hom<C, X, X> {\n    finit" ['H', 'o', 'm', '<', 'C', ',', ' ', 'X', ',', ' ', 'X', '>', ' ', '{', '\n', ' ', ' ', ' ', ' ', 'f', 'i', 'n', 'i', 't'] rfl rfl

private def categoryPiece12 : Piece 24 :=
  Piece.literal "e::lookup::<C::identitie" ['e', ':', ':', 'l', 'o', 'o', 'k', 'u', 'p', ':', ':', '<', 'C', ':', ':', 'i', 'd', 'e', 'n', 't', 'i', 't', 'i', 'e'] rfl rfl

private def categoryPiece13 : Piece 24 :=
  Piece.literal "s>(X)\n}\n\npub fn compose<" ['s', '>', '(', 'X', ')', '\n', '}', '\n', '\n', 'p', 'u', 'b', ' ', 'f', 'n', ' ', 'c', 'o', 'm', 'p', 'o', 's', 'e', '<'] rfl rfl

private def categoryPiece14 : Piece 24 :=
  Piece.literal "C: Category, X: Obj<C>, " ['C', ':', ' ', 'C', 'a', 't', 'e', 'g', 'o', 'r', 'y', ',', ' ', 'X', ':', ' ', 'O', 'b', 'j', '<', 'C', '>', ',', ' '] rfl rfl

private def categoryPiece15 : Piece 24 :=
  Piece.literal "Y: Obj<C>, Z: Obj<C>>(\n " ['Y', ':', ' ', 'O', 'b', 'j', '<', 'C', '>', ',', ' ', 'Z', ':', ' ', 'O', 'b', 'j', '<', 'C', '>', '>', '(', '\n', ' '] rfl rfl

private def categoryPiece16 : Piece 24 :=
  Piece.literal "   g: Hom<C, Y, Z>, f: H" [' ', ' ', ' ', 'g', ':', ' ', 'H', 'o', 'm', '<', 'C', ',', ' ', 'Y', ',', ' ', 'Z', '>', ',', ' ', 'f', ':', ' ', 'H'] rfl rfl

private def categoryPiece17 : Piece 24 :=
  Piece.literal "om<C, X, Y>\n) -> Hom<C, " ['o', 'm', '<', 'C', ',', ' ', 'X', ',', ' ', 'Y', '>', '\n', ')', ' ', '-', '>', ' ', 'H', 'o', 'm', '<', 'C', ',', ' '] rfl rfl

private def categoryPiece18 : Piece 24 :=
  Piece.literal "X, Z> {\n    finite::look" ['X', ',', ' ', 'Z', '>', ' ', '{', '\n', ' ', ' ', ' ', ' ', 'f', 'i', 'n', 'i', 't', 'e', ':', ':', 'l', 'o', 'o', 'k'] rfl rfl

private def categoryPiece19 : Piece 24 :=
  Piece.literal "up::<C::composition>(g, " ['u', 'p', ':', ':', '<', 'C', ':', ':', 'c', 'o', 'm', 'p', 'o', 's', 'i', 't', 'i', 'o', 'n', '>', '(', 'g', ',', ' '] rfl rfl

private def categoryPiece20 : Piece 5 :=
  Piece.literal "f)\n}\n" ['f', ')', '\n', '}', '\n'] rfl rfl

private def categoryPiece21 : Piece 48 := categoryPiece0.append categoryPiece1

private def categoryPiece22 : Piece 48 := categoryPiece3.append categoryPiece4

private def categoryPiece23 : Piece 72 := categoryPiece2.append categoryPiece22

private def categoryPiece24 : Piece 120 := categoryPiece21.append categoryPiece23

private def categoryPiece25 : Piece 48 := categoryPiece5.append categoryPiece6

private def categoryPiece26 : Piece 48 := categoryPiece8.append categoryPiece9

private def categoryPiece27 : Piece 72 := categoryPiece7.append categoryPiece26

private def categoryPiece28 : Piece 120 := categoryPiece25.append categoryPiece27

private def categoryPiece29 : Piece 240 := categoryPiece24.append categoryPiece28

private def categoryPiece30 : Piece 48 := categoryPiece10.append categoryPiece11

private def categoryPiece31 : Piece 48 := categoryPiece13.append categoryPiece14

private def categoryPiece32 : Piece 72 := categoryPiece12.append categoryPiece31

private def categoryPiece33 : Piece 120 := categoryPiece30.append categoryPiece32

private def categoryPiece34 : Piece 48 := categoryPiece16.append categoryPiece17

private def categoryPiece35 : Piece 72 := categoryPiece15.append categoryPiece34

private def categoryPiece36 : Piece 29 := categoryPiece19.append categoryPiece20

private def categoryPiece37 : Piece 53 := categoryPiece18.append categoryPiece36

private def categoryPiece38 : Piece 125 := categoryPiece35.append categoryPiece37

private def categoryPiece39 : Piece 245 := categoryPiece33.append categoryPiece38

private def categoryPiece40 : Piece 485 := categoryPiece29.append categoryPiece39

private def category : Piece 485 := categoryPiece40

private def exactPiece0 : Piece 24 :=
  Piece.literal "pub indexed meadow RR(Ca" ['p', 'u', 'b', ' ', 'i', 'n', 'd', 'e', 'x', 'e', 'd', ' ', 'm', 'e', 'a', 'd', 'o', 'w', ' ', 'R', 'R', '(', 'C', 'a'] rfl rfl

private def exactPiece1 : Piece 7 :=
  Piece.literal "uchy);\n" ['u', 'c', 'h', 'y', ')', ';', '\n'] rfl rfl

private def exactPiece2 : Piece 31 := exactPiece0.append exactPiece1

private def exact : Piece 31 := exactPiece2

/-- Without exact declarations in the request, the category module scans cleanly. -/
theorem category_scanned : (checkExactHeaders category.text 0 "" [] {}).toBool = true := by
  unfold checkExactHeaders SourceText.File.ofText
  rw [category.reader_eq category.text rfl category.byteSize]
  decide +kernel

/-- An exact declaration absent from the request fails the scan. -/
theorem unlisted_exact_rejected : (checkExactHeaders exact.text 0 "" [] {}).toBool = false := by
  unfold checkExactHeaders SourceText.File.ofText
  rw [exact.reader_eq exact.text rfl exact.byteSize]
  decide +kernel

end VastitasOracle.SourceScan.Regression
