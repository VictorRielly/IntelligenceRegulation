import TowerColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 110000

namespace TowerLater

open ZK60.Exec (Fp Fp2)
open ZK60.B6b.TowerExec (Col genTarget pairsOf eqW)

private theorem fp_mul_swap (a b : Fp) : a.mul b = b.mul a := by
  unfold Fp.mul
  rw [Nat.mul_comm]

private theorem fp_add_swap (a b : Fp) (ha : a.Canon) (hb : b.Canon) : a.add b = b.add a := by
  apply Fp.toGF_injective (Fp.add_canon _ _) (Fp.add_canon _ _)
  rw [Fp.toGF_add _ _ ha hb, Fp.toGF_add _ _ hb ha, add_comm]

theorem column_mul_swap (a b : Fp2) : a.mul b = b.mul a := by
  unfold Fp2.mul
  dsimp only
  rw [fp_mul_swap b.c0 a.c0, fp_mul_swap b.c1 a.c1, fp_mul_swap b.c0 a.c1, fp_mul_swap b.c1 a.c0]
  rw [fp_add_swap (a.c0.mul b.c1) (a.c1.mul b.c0) (Fp.mul_canon _ _) (Fp.mul_canon _ _)]

theorem pairs_length : ∀ words : List Fp, (pairsOf words).length = words.length / 2
  | [] => rfl
  | [_] => by simp [pairsOf]
  | a :: b :: rest => by
    rw [pairsOf, List.length_cons, pairs_length rest]
    simp only [List.length_cons]
    omega

def rawPair (words : List Fp) (i : Nat) : Fp2 :=
  ⟨words.getD (2 * i) Fp.zero, words.getD (2 * i + 1) Fp.zero⟩

theorem pairs_get (words : List Fp) (i : Nat) (inside : 2 * i + 1 < words.length) :
    (pairsOf words).getD i Fp2.zero = rawPair words i := by
  match words with
  | [] => simp at inside
  | [_] => simp only [List.length_cons, List.length_nil] at inside; omega
  | a :: b :: rest =>
    match i with
    | 0 => rfl
    | n + 1 =>
      have first : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [pairsOf, rawPair, first]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have remains : 2 * n + 1 < rest.length := by simp only [List.length_cons] at inside; omega
      simpa only [rawPair, List.getD_eq_getElem?_getD] using pairs_get rest n remains
termination_by words.length

def rowFold (point : List Fp2) (acc : Fp2) (part : Fp2 × Nat) : Fp2 :=
  acc.add ((eqW point part.2).mul part.1)

theorem later_column_model (point : List Fp2) (rows : Nat) (column : Col)
    (lanes : column.words.length = (rows + 1) * 2) :
    genTarget ((List.range rows).map (eqW point)) rows column =
      some (((pairsOf column.words).take rows).zipIdx.foldl (rowFold point) Fp2.zero,
        rawPair column.words rows) := by
  have length : (pairsOf column.words).length = rows + 1 := by
    rw [pairs_length, lanes]
    omega
  have takeLen : ((pairsOf column.words).take rows).length = rows := by
    rw [List.length_take, length, Nat.min_eq_left (by omega)]
  let taken := (pairsOf column.words).take rows
  have zip : List.zip ((List.range rows).map (eqW point)) taken =
      taken.zipIdx.map (fun (w, i) => (eqW point i, w)) := by
    apply List.ext_getElem
    · simp [taken, takeLen, length]
    · intro i left right
      rw [List.getElem_zip, List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_zipIdx]
      rw [Nat.zero_add]
  have inside : rows < (pairsOf column.words).length := by omega
  have maskFits : 2 * rows + 1 < column.words.length := by omega
  unfold genTarget
  rw [if_pos inside, pairs_get column.words rows maskFits]
  change some ((List.zip ((List.range rows).map (eqW point)) taken).foldl _ Fp2.zero, _) = _
  rw [zip, List.foldl_map]
  have same : (fun acc (part : Fp2 × Nat) => acc.add (part.1.mul (eqW point part.2))) = rowFold point := by
    funext acc part
    rw [rowFold, column_mul_swap part.1 (eqW point part.2)]
  rw [same]

#print axioms column_mul_swap
#print axioms pairs_get
#print axioms later_column_model

end TowerLater
