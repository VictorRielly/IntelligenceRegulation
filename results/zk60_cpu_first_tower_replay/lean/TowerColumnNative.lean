import TowerColumnModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace TowerColumn

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp Fp2)
open ZK60.B6b.TowerExec (eqW srcCol)
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord fromWord toWord_fromWord next_index slice_read)

private theorem admitted_words (words : Slice field.Fp)
    (canonical : ∀ w ∈ words.val, (toExecFp w).Canon) :
    first_column.canonical words = ok true := by
  have modulus : field.P.val = ZK60.Circuit.gP := by rw [field.P]; rfl
  have check (remaining : Nat) : ∀ (i : Usize), i.val + remaining = words.length →
      first_column.canonical_loop words i = ok true := by
    induction remaining with
    | zero =>
      intro i finished
      have stop : ¬ i < words.len := by
        change ¬ i.val < words.length
        omega
      unfold first_column.canonical_loop
      rw [loop]
      simp [first_column.canonical_loop.body, stop]
    | succ remaining ih =>
      intro i count
      have active : i.val < words.length := by omega
      have live : i < words.len := active
      let word := words.val[i.val]
      have read : Slice.index_usize words i = ok word := slice_read words i active
      have good : word.val < field.P.val := by
        rw [modulus]
        exact canonical word (List.getElem_mem _)
      obtain ⟨j, inc, jVal⟩ := next_index i words.length active words.length_ineq
      have advance : first_column.canonical_loop.body words i = ok (cont j) := by
        simp [first_column.canonical_loop.body, live, read, Nat.not_le_of_lt good, inc]
      unfold first_column.canonical_loop
      rw [loop]
      simp only [advance, bind_ok]
      exact ih j (by omega)
  exact check words.length 0#usize (by simp)

/-- Fold the authenticated A rows and then H rows, exposing the last H pair as the mask target. -/
theorem fold_authenticated_refines (position : Usize) (a h : Slice field.Fp) (mask : field.Fp2)
    (point : Slice field.Fp2) (aRows hRows rounds : Usize)
    (aCount : a.len = aRows) (hCount : h.len = hRows) (pointCount : point.len = rounds)
    (canA : ∀ w ∈ a.val, (toExecFp w).Canon) (canH : ∀ w ∈ h.val, (toExecFp w).Canon)
    (bits : point.length ≤ Usize.numBits) (room : a.length + h.length ≤ Usize.max) :
    ∃ g, first_column.fold_authenticated position a h mask point aRows hRows rounds = ok (.Ok g) ∧
      g.at = position ∧ toWord g.mask = toWord mask ∧
      srcCol ((List.range (a.length + h.length)).map (eqW (point.val.map toWord))) (a.length + h.length)
        (a.val.map toExecFp ++ h.val.map toExecFp ++ [(toWord mask).c0, (toWord mask).c1]) =
          some (toWord g.folded_source, toWord g.mask) := by
  obtain ⟨first, runA, modelA⟩ := fold_rows_refines a point 0#usize field.Fp2.ZERO bits (by
    change 0 + a.length ≤ Usize.max
    omega)
  obtain ⟨out, runH, modelH⟩ := fold_rows_refines h point a.len first bits room
  refine ⟨⟨position, out, mask⟩, ?_, rfl, rfl, ?_⟩
  · simp only [first_column.fold_authenticated, ← aCount, ← hCount, ← pointCount,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, admitted_words a canA, admitted_words h canH,
      runA, runH, bind_ok]
  · have run := source_column_model (point.val.map toWord) (a.val.map toExecFp) (h.val.map toExecFp) (toWord mask)
    simp only [List.length_map, show a.val.length = a.length from rfl, show h.val.length = h.length from rfl] at run
    rw [run]
    let wordsH := h.val.map toExecFp
    let rowPoint := point.val.map toWord
    let stateA := (a.val.map toExecFp).zipIdx.foldl (sumRow rowPoint 0) Fp2.zero
    have state : toWord first = stateA := by
      simpa only [SlotIrEval.toWord_zero, show (0#usize).val = 0 from rfl, stateA, rowPoint] using modelA
    have offset : (fun acc entry => sumRow rowPoint 0 acc (Prod.map id (· + a.length) entry)) =
        sumRow rowPoint a.length := by
      funext sum entry
      simp only [sumRow, Prod.map, id_eq, Nat.zero_add, Nat.add_comm]
    have hView : (wordsH.zipIdx a.length).foldl (sumRow rowPoint 0) stateA = toWord out := by
      rw [← Nat.add_zero a.length, ← List.map_snd_add_zipIdx_eq_zipIdx, List.foldl_map, offset]
      have lengthA : a.len.val = a.length := rfl
      simpa only [state, lengthA, rowPoint, wordsH] using modelH.symm
    exact congrArg (fun x => some (x, toWord mask)) hView

#print axioms fold_authenticated_refines

end TowerColumn
