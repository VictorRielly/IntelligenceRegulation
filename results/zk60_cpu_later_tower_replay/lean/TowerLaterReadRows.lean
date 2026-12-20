import TowerLaterPairModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 145000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result ControlFlow slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (pairsOf)
open D102.FieldBridge (toExecFp)
open SlotIrEval (toWord fromWord toWord_fromWord next_index spec_success)
open alloc.vec (Vec)
open private SlotIrEval.vec_read from SlotIrEvalBridge

theorem raw_pair_read (v : Vec U64) (i lo hi : Nat)
    (lower : lo < v.length) (upper : hi < v.length) (loEq : lo = 2 * i) (hiEq : hi = 2 * i + 1) :
    rawPair (v.val.map toExecFp) i = toWord (⟨v.val[lo], v.val[hi]⟩ : field.Fp2) := by
  unfold rawPair toWord
  have loRaw : lo < v.val.length := lower
  have hiRaw : hi < v.val.length := upper
  have hiSucc : hi = lo + 1 := by omega
  rw [← loEq, ← hiSucc]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem loRaw,
    List.getElem?_eq_getElem hiRaw, Option.map_some, Option.getD_some]
  rfl

/-- Each folded row reads its two consecutive field words in the authenticated order. -/
theorem read_rows_refines (rows : Usize) (point : Slice field.Fp2) (raw : Vec U64)
    (pointBits : point.length ≤ Usize.numBits) (wordCount : raw.length = (rows.val + 1) * 2) :
    ∃ out, later_rung.read_column_loop rows point raw 0#usize field.Fp2.ZERO = ok out ∧
      toWord out = ((pairsOf (raw.val.map toExecFp)).take rows.val).zipIdx.foldl
        (rowFold (point.val.map toWord)) Fp2.zero := by
  let entries := ((pairsOf (raw.val.map toExecFp)).take rows.val).zipIdx
  have countPairs : (pairsOf (raw.val.map toExecFp)).length = rows.val + 1 := by
    rw [pairs_length, List.length_map, ← show raw.length = raw.val.length from rfl, wordCount]
    omega
  have count : entries.length = rows.val := by
    simp only [entries, List.length_zipIdx, List.length_take, countPairs, Nat.min_eq_left (by omega : rows.val ≤ rows.val + 1)]
  let step := rowFold (point.val.map toWord)
  have run (rem : Nat) : ∀ (i : Usize) (acc : field.Fp2), i.val + rem = rows.val →
      ∃ out, later_rung.read_column_loop rows point raw i acc = ok out ∧
        toWord out = (entries.drop i.val).foldl step (toWord acc) := by
    induction rem with
    | zero =>
      intro i acc atEnd
      have stop : ¬ i < rows := by change ¬ i.val < rows.val; omega
      have done : entries.length ≤ i.val := by omega
      refine ⟨acc, ?_, by simp [List.drop_eq_nil_of_le done]⟩
      unfold later_rung.read_column_loop
      rw [loop]
      simp [later_rung.read_column_loop.body, stop]
    | succ rem ih =>
      intro i acc running
      have live : i.val < rows.val := by omega
      have loopOn : i < rows := live
      have lenBound : raw.length ≤ Usize.max := by
        simpa only [Vec.deref, Slice.from_val, Vec.length] using raw.deref.length_ineq
      have two : (2#usize).val = 2 := by scalar_tac
      obtain ⟨lo, mulRun, mulVal⟩ := spec_success (Usize.mul_spec (x := 2#usize) (y := i) (by
        rw [two]
        omega))
      rw [two] at mulVal
      have one : (1#usize).val = 1 := by scalar_tac
      obtain ⟨hi, addRun, addVal⟩ := spec_success (Usize.add_spec (x := lo) (y := 1#usize) (by
        rw [one]
        omega))
      rw [one] at addVal
      have inLo : lo.val < raw.length := by omega
      have inHi : hi.val < raw.length := by omega
      have hiEq : hi.val = 2 * i.val + 1 := by omega
      let data : field.Fp2 := ⟨raw.val[lo.val], raw.val[hi.val]⟩
      let current := rawPair (raw.val.map toExecFp) i.val
      have readLo := SlotIrEval.vec_read raw lo inLo
      have readHi := SlotIrEval.vec_read raw hi inHi
      have pack : field.Fp2.new raw.val[lo.val] raw.val[hi.val] = ok data := rfl
      have dataView : current = toWord data := raw_pair_read raw i.val lo.val hi.val inLo inHi mulVal hiEq
      have active : i.val < entries.length := by omega
      have entry : entries[i.val] = (current, i.val) := by
        have indexed : (pairsOf (raw.val.map toExecFp))[i.val] = current := by
          rw [List.getElem_eq_getD Fp2.zero, pairs_get]
          simpa only [List.length_map] using (show 2 * i.val + 1 < raw.length by omega)
        simp only [entries, List.getElem_zipIdx, List.getElem_take, Nat.zero_add, indexed]
      obtain ⟨weight, weightRun, weightValue⟩ := TowerColumn.row_weight_refines point i pointBits
      obtain ⟨j, inc, jVal⟩ := next_index i rows.val live (by scalar_tac)
      let next := fromWord ((toWord acc).add ((toWord weight).mul (toWord data)))
      obtain ⟨out, ran, model⟩ := ih j next (by omega)
      have body : later_rung.read_column_loop.body rows point raw i acc = ok (cont (j, next)) := by
        simp only [later_rung.read_column_loop.body, loopOn, if_true, mulRun, readLo, addRun, readHi,
          pack, weightRun, SlotIrEval.mul_run, SlotIrEval.add_run, toWord_fromWord, inc, bind_ok, bind_tc_ok]
        rfl
      refine ⟨out, ?_, ?_⟩
      · unfold later_rung.read_column_loop
        rw [loop]
        simp only [body, bind_ok]
        exact ran
      · rw [model, jVal, List.drop_eq_getElem_cons active, List.foldl_cons, entry]
        simp only [next, step, rowFold, toWord_fromWord, weightValue, dataView]
  obtain ⟨out, ran, model⟩ := run rows.val 0#usize field.Fp2.ZERO (by simp)
  refine ⟨out, ran, ?_⟩
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, SlotIrEval.toWord_zero] using model

#print axioms read_rows_refines

end TowerLater
