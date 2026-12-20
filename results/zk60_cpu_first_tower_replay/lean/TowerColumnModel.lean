import TowerColumn
import ZK60Formal.B6bFirstExec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace TowerColumn

open ZK60.Exec (Fp Fp2)
open ZK60.B6b.TowerExec (eqW srcCol)

private theorem source_rows_indexed (point : List Fp2) (words : List Fp) :
    List.zip ((List.range words.length).map (eqW point)) words =
      words.zipIdx.map fun (word, i) => (eqW point i, word) := by
  apply List.ext_getElem
  · simp
  · intro i left right
    rw [List.getElem_zip, List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_zipIdx]
    rw [Nat.zero_add]

/-- Once both columns are authenticated, the installed A/H split reads exactly the concatenated source column. -/
theorem source_column_model (point : List Fp2) (a h : List Fp) (mask : Fp2) :
    srcCol ((List.range (a.length + h.length)).map (eqW point)) (a.length + h.length)
      (a ++ h ++ [mask.c0, mask.c1]) =
      some ((h.zipIdx a.length).foldl (sumRow point 0)
        (a.zipIdx.foldl (sumRow point 0) Fp2.zero), mask) := by
  let combined := a ++ h
  have count : combined.length = a.length + h.length := List.length_append
  change srcCol ((List.range (a.length + h.length)).map (eqW point)) (a.length + h.length)
    (combined ++ [mask.c0, mask.c1]) = _
  rw [← count]
  unfold srcCol
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    ↓reduceIte, List.take_left, source_rows_indexed]
  have lower : (combined ++ [mask.c0, mask.c1]).getD combined.length Fp.zero = mask.c0 := by
    simp [List.getD_eq_getElem?_getD]
  have upper : (combined ++ [mask.c0, mask.c1]).getD (combined.length + 1) Fp.zero = mask.c1 := by
    simp [List.getD_eq_getElem?_getD]
  have foldZip : (combined.zipIdx.map (fun (word, i) => (eqW point i, word))).foldl
      (fun acc pair => acc.add (pair.1.mulBase pair.2)) Fp2.zero =
        combined.zipIdx.foldl (sumRow point 0) Fp2.zero := by
    let reorder (p : Fp × Nat) := (eqW point p.2, p.1)
    let append (acc : Fp2) (p : Fp2 × Fp) := acc.add (p.1.mulBase p.2)
    have same : (fun acc p => append acc (reorder p)) = sumRow point 0 := by
      funext acc pair
      simp only [reorder, append, sumRow, Nat.zero_add]
    change ((combined.zipIdx.map reorder).foldl append Fp2.zero) = _
    rw [List.foldl_map, same]
  have twoFolds : combined.zipIdx.foldl (sumRow point 0) Fp2.zero =
      (h.zipIdx a.length).foldl (sumRow point 0) (a.zipIdx.foldl (sumRow point 0) Fp2.zero) := by
    change (a ++ h).zipIdx.foldl (sumRow point 0) Fp2.zero = _
    rw [List.zipIdx_append, List.foldl_append, Nat.zero_add]
  rw [lower, upper, foldZip, twoFolds]

#print axioms source_column_model

end TowerColumn
