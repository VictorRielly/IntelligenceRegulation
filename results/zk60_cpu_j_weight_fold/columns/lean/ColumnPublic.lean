import ColumnRun
import WeightFoldPlacement

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open ZK60.Exec
open ZK60.Exec.Block (Hist)
open ZK60.Exec.Block.Join.W16 (drSeg)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.Exec.Block.Join.R13H.Pub
open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)

private theorem fold_segment_for_public_table
    (matrix : Slice I8) (rows cols : Usize) (multipliers : Slice U64) (draws : Slice field.Fp2)
    (start stop : Usize) (rowLog colLog : Nat)
    (rowsExact : rows.val = 2 ^ rowLog) (colsExact : cols.val = 2 ^ colLog) (logBound : colLog ≤ 14)
    (endpoint : stop.val = start.val + colLog) (fits : stop.val ≤ draws.val.length)
    (modelMatrix : List Int) (modelMultipliers : List Nat) (table : List Fp2)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      modelMatrix modelMultipliers)
    (size : modelMatrix.length = 2 ^ rowLog * 2 ^ colLog)
    (weights : ∀ weight ∈ modelMatrix, -127 ≤ weight ∧ weight ≤ 127)
    (mulCount : modelMultipliers.length = 2 ^ colLog) (small : ∀ value ∈ modelMultipliers, value ≤ 2 ^ 14)
    (expected : wtFoldWithMode .columns true modelMatrix (2 ^ rowLog) (2 ^ colLog) modelMultipliers
      (eqTableMsb (drSeg (draws.val.map toWord) start.val colLog)) = .ok table) :
    ∃ out, weight_fold.column_tables.fold_segment matrix rows cols multipliers draws start stop = ok (.Ok out) ∧
      out.val.map toWord = table := by
  obtain ⟨point, borrowed, drawCount, drawView⟩ := column_draw_window draws start stop colLog endpoint fits
  have width : point.val.length < System.Platform.numBits := by
    rw [drawCount]
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  have rowsPower : rows.val.isPowerOfTwo := by
    rw [rowsExact]
    exact ⟨rowLog, rfl⟩
  have safe : cols.val ≤ wfBound := by
    rw [colsExact]
    exact (Nat.pow_le_pow_right (by decide) logBound).trans (show 2 ^ 14 ≤ wfBound by decide +kernel)
  have area : matrix.val.length = rows.val * cols.val := by
    rw [← placed.weights, List.length_map] at size
    rwa [rowsExact, colsExact]
  have count : multipliers.val.length = cols.val := by
    rw [← placed.coefficients, List.length_map] at mulCount
    exact mulCount.trans colsExact.symm
  have allowedWeight : ∀ value ∈ matrix.val, -127 ≤ value.val := by
    intro value seen
    have member : value.val ∈ modelMatrix := placed.weights ▸ List.mem_map.mpr ⟨value, seen, rfl⟩
    exact (weights _ member).1
  have allowedCoefficient : ∀ value ∈ multipliers.val, value.val ≤ 2 ^ 14 := by
    intro value seen
    have member : value.val ∈ modelMultipliers := placed.coefficients ▸ List.mem_map.mpr ⟨value, seen, rfl⟩
    exact small _ member
  obtain ⟨out, ran, words⟩ := native_fold_columns matrix rows cols multipliers point area count width
    (by rw [drawCount]; exact colsExact) rowsPower safe allowedWeight allowedCoefficient
  let pointWords := point.val.map toWord
  have pointCount : pointWords.length = colLog := by simpa only [List.length_map, pointWords] using drawCount
  have exactTable : wtFoldWithMode .columns true modelMatrix (2 ^ rowLog) (2 ^ colLog) modelMultipliers
      (eqTableMsb pointWords) = .ok table := by simpa only [pointWords, drawView] using expected
  unfold wtFoldWithMode at exactTable
  rw [wt_refuse_columns rowLog colLog modelMatrix modelMultipliers pointWords size mulCount small pointCount,
    wt_hasMin_false modelMatrix weights, wf_if_neg Bool.false_ne_true, wf_if_neg Bool.false_ne_true] at exactTable
  rw [rowsExact, colsExact, placed.weights, placed.coefficients] at words
  exact ⟨out, by simp only [weight_fold.column_tables.fold_segment, borrowed, bind_ok, ran],
    words.trans (Except.ok.inj exactTable)⟩

theorem native_slot11_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (valid : publicBlock.Valid) (hist : Hist) (draws : Slice field.Fp2) (drawCount : 21 ≤ draws.val.length)
    (matrix : Slice I8) (multipliers : Slice U64)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      (wpMatG layer publicBlock) (wpCoefG layer publicBlock)) :
    ∃ out, weight_fold.column_tables.slot11_table matrix multipliers draws = ok (.Ok out) ∧
      out.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 11 hist (draws.val.map toWord) 0 := by
  have first : (7#usize).val = 7 := by scalar_tac
  have last : (21#usize).val = 21 := by scalar_tac
  exact fold_segment_for_public_table matrix 4096#usize 16384#usize multipliers draws 7#usize 21#usize 12 14
    (by scalar_tac) (by scalar_tac) (by decide) (by scalar_tac) (by simpa only [last] using drawCount)
    _ _ _ placed (wp_padMat_length 12 14 _) (wp_padMat_range 12 14 _ (wp_wgE_range layer publicBlock valid))
    (wp_padVec_length 14 _) (wp_padVec_range 14 _ (wp_mgE_le layer publicBlock valid))
    (by simpa only [first] using
      (wp_shdU1_fold11 layer publicBlock hist (draws.val.map toWord) true valid (shieldShape layer).nG))

theorem native_slot12_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (valid : publicBlock.Valid) (hist : Hist) (draws : Slice field.Fp2) (drawCount : 14 ≤ draws.val.length)
    (matrix : Slice I8) (multipliers : Slice U64)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      (wpMatU layer publicBlock) (wpCoefU layer publicBlock)) :
    ∃ out, weight_fold.column_tables.slot12_table matrix multipliers draws = ok (.Ok out) ∧
      out.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 12 hist (draws.val.map toWord) 0 := by
  have first : (0#usize).val = 0 := by scalar_tac
  have last : (14#usize).val = 14 := by scalar_tac
  exact fold_segment_for_public_table matrix 4096#usize 16384#usize multipliers draws 0#usize 14#usize 12 14
    (by scalar_tac) (by scalar_tac) (by decide) (by scalar_tac) (by simpa only [last] using drawCount)
    _ _ _ placed (wp_padMat_length 12 14 _) (wp_padMat_range 12 14 _ (wp_wuE_range layer publicBlock valid))
    (wp_padVec_length 14 _) (wp_padVec_range 14 _ (wp_muE_le layer publicBlock valid))
    (by simpa only [first] using
      (wp_shdU1_fold12 layer publicBlock hist (draws.val.map toWord) true valid (shieldShape layer).nG))

theorem native_slot13_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (valid : publicBlock.Valid) (hist : Hist) (draws : Slice field.Fp2) (drawCount : 19 ≤ draws.val.length)
    (matrix : Slice I8) (multipliers : Slice U64)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      (wpMatD layer publicBlock) (wpCoefD layer publicBlock)) :
    ∃ out, weight_fold.column_tables.slot13_table matrix multipliers draws = ok (.Ok out) ∧
      out.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 13 hist (draws.val.map toWord) 0 := by
  have first : (7#usize).val = 7 := by scalar_tac
  have last : (19#usize).val = 19 := by scalar_tac
  exact fold_segment_for_public_table matrix 16384#usize 4096#usize multipliers draws 7#usize 19#usize 14 12
    (by scalar_tac) (by scalar_tac) (by decide) (by scalar_tac) (by simpa only [last] using drawCount)
    _ _ _ placed (wp_padMat_length 14 12 _) (wp_padMat_range 14 12 _ (wp_wdE_range layer publicBlock valid))
    (wp_padVec_length 12 _) (wp_padVec_range 12 _ (wp_mdE_le layer publicBlock valid))
    (by simpa only [first] using
      (wp_shdU1_fold13 layer publicBlock hist (draws.val.map toWord) true valid (shieldShape layer).nG))

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_slot11_public
#print axioms SlotVerify.WeightFold.Native.native_slot12_public
#print axioms SlotVerify.WeightFold.Native.native_slot13_public
