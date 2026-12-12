import VastitasKernel.AssemblyText

/-! The offset tables of the physical exact-declaration scan, checked by kernel
evaluation against a list of rows. Lookups agree with the rows, the table does
not depend on the order of insertions, erasing every row leaves exactly
`empty`, and the trie is no deeper than the bits of its largest offset. -/
namespace VastitasKernel.OffsetTableRegression
open AssemblyText

/-- Equal shapes and rows. -/
private def same : OffsetTable Nat → OffsetTable Nat → Bool
  | .empty, .empty => true
  | .node a z o, .node b z' o' => a == b && same z z' && same o o'
  | _, _ => false

private def depth : OffsetTable Nat → Nat
  | .empty => 0
  | .node _ zero one => max (depth zero) (depth one) + 1

private def build (keys : List Nat) : OffsetTable Nat :=
  keys.foldl (fun t k => t.insert k (k * 3 + 1)) .empty

private def model (keys : List Nat) (k : Nat) : Option Nat :=
  if keys.contains k then some (k * 3 + 1) else none

/-- Offsets of every bit length up to 20, with shared and disjoint prefixes. -/
private def keys : List Nat :=
  [0, 1, 2, 3, 4, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1024, 4095, 4096,
   65535, 65536, 524287, 524288, 1048575]

private def probes : List Nat := keys ++ [6, 7, 9, 1023, 1025, 65534, 1048574, 1048576, 2097151]

example : probes.all (fun k => (build keys).get? k == model keys k) = true := by decide +kernel
example : probes.all (fun k => (build keys).contains k == keys.contains k) = true := by decide +kernel

/-- Insertion order does not change the table. -/
example : same (build keys) (build keys.reverse) = true := by decide +kernel

/-- Inserting at a present offset replaces its row. -/
example : ((build keys).insert 233 0).get? 233 = some 0 := by decide +kernel
example : same (((build keys).insert 233 0).insert 233 (233 * 3 + 1)) (build keys) = true := by
  decide +kernel

/-- Erasing in another order prunes every node. -/
example : same (keys.reverse.foldl OffsetTable.erase (build keys)) .empty = true := by decide +kernel
example : (keys.foldl OffsetTable.erase (build keys)).isEmpty = true := by decide +kernel

/-- Erasing some rows leaves the table built from the rest. -/
example : same ([4096, 0, 89, 1048575].foldl OffsetTable.erase (build keys))
    (build (keys.filter (fun k => !([4096, 0, 89, 1048575].contains k)))) = true := by decide +kernel

/-- Erasing an absent offset changes nothing. -/
example : same ((build keys).erase 7) (build keys) = true := by decide +kernel

/-- Offsets below `2 ^ 20` take at most 20 bit levels and the node of the offset. -/
example : depth (build keys) ≤ 21 := by decide +kernel

end VastitasKernel.OffsetTableRegression
