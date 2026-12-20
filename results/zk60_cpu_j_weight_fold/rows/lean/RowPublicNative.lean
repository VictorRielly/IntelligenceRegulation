import WeightFoldRun
import RowDrawSegment
import RowPublicModel

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas.Std Result slot_weight_fold
open ZK60.Exec (Fp2 wfBound wtFoldWithMode eqTableMsb)
open ZK60.Exec.Block (Hist)
open ZK60.Exec.Block.Join.W16 (drSeg)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.Exec.Block.Join.R13H.Pub
open ZK60.RunShape.Shield (ShieldLayer shieldShape)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)

private theorem fold_for_public_table
    (rows : Usize) (rowLog : Nat) (rowsExact : rows.val = 2 ^ rowLog)
    (width : rowLog < System.Platform.numBits) (safe : rows.val ≤ wfBound)
    (matrix : Slice I8) (multipliers : Slice U64) (point : Slice field.Fp2)
    (pointCount : point.val.length = rowLog)
    (modelMatrix : List Int) (modelMultipliers : List Nat) (table : List Fp2)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      modelMatrix modelMultipliers)
    (size : modelMatrix.length = 2 ^ rowLog * 2 ^ 12)
    (weights : ∀ weight ∈ modelMatrix, -127 ≤ weight ∧ weight ≤ 127)
    (mulCount : modelMultipliers.length = 2 ^ rowLog) (small : ∀ value ∈ modelMultipliers, value ≤ 2 ^ 14)
    (expected : wtFoldWithMode .rows true modelMatrix (2 ^ rowLog) (2 ^ 12) modelMultipliers
      (eqTableMsb (point.val.map toWord)) = .ok table) :
    ∃ out, weight_fold.fold_weight_rows matrix rows 4096#usize multipliers point = ok (.Ok out) ∧
      out.val.map toWord = table := by
  have colsVal : (4096#usize).val = 2 ^ 12 := by scalar_tac
  have area : matrix.val.length = rows.val * (4096#usize).val := by
    rw [← placed.weights, List.length_map] at size
    rw [rowsExact, colsVal]
    exact size
  have count : multipliers.val.length = rows.val := by
    rw [← placed.coefficients, List.length_map] at mulCount
    exact mulCount.trans rowsExact.symm
  have allowedWeight : ∀ value ∈ matrix.val, -127 ≤ value.val := by
    intro value seen
    have member : value.val ∈ modelMatrix := placed.weights ▸ List.mem_map.mpr ⟨value, seen, rfl⟩
    exact (weights _ member).1
  have allowedCoefficient : ∀ value ∈ multipliers.val, value.val ≤ 2 ^ 14 := by
    intro value seen
    have member : value.val ∈ modelMultipliers := placed.coefficients ▸ List.mem_map.mpr ⟨value, seen, rfl⟩
    exact small _ member
  have colsPower : (4096#usize).val.isPowerOfTwo := by rw [colsVal]; decide +kernel
  obtain ⟨out, ran, folded⟩ := native_fold_rows matrix rows 4096#usize multipliers point area count
    (by rw [pointCount]; exact width) (by rw [pointCount]; exact rowsExact)
    colsPower safe allowedWeight allowedCoefficient
  rw [placed.weights, placed.coefficients, rowsExact, colsVal] at folded
  exact ⟨out, ran, folded.trans (published_row_fold rowLog 12 modelMatrix modelMultipliers
    (point.val.map toWord) table size weights mulCount small (by simpa only [List.length_map] using pointCount)
    expected)⟩

private theorem wide_table_matches
    (matrix : Slice I8) (multipliers : Slice U64) (draws : Slice field.Fp2) (fits : 19 ≤ draws.val.length)
    (modelMatrix : List Int) (modelMultipliers : List Nat) (table : List Fp2)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      modelMatrix modelMultipliers)
    (size : modelMatrix.length = 2 ^ 12 * 2 ^ 12)
    (weights : ∀ weight ∈ modelMatrix, -127 ≤ weight ∧ weight ≤ 127)
    (mulCount : modelMultipliers.length = 2 ^ 12) (small : ∀ value ∈ modelMultipliers, value ≤ 2 ^ 14)
    (expected : wtFoldWithMode .rows true modelMatrix (2 ^ 12) (2 ^ 12) modelMultipliers
      (eqTableMsb (drSeg (draws.val.map toWord) 7 12)) = .ok table) :
    ∃ out, row_tables.fold_wide_rows matrix multipliers draws = ok (.Ok out) ∧ out.val.map toWord = table := by
  have width : 12 < System.Platform.numBits := by rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
  have rows : (4096#usize).val = 2 ^ 12 := by scalar_tac
  have safe : (4096#usize).val ≤ wfBound := by rw [rows]; decide +kernel
  obtain ⟨point, sliceRun, count, view⟩ := wide_draws_runs draws fits
  obtain ⟨out, ran, matched⟩ := fold_for_public_table 4096#usize 12 rows width safe matrix multipliers point
    count modelMatrix modelMultipliers table placed size weights mulCount small (by simpa only [view] using expected)
  exact ⟨out, by simp only [row_tables.fold_wide_rows, sliceRun, bind_ok, ran], matched⟩

theorem native_slot5_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (valid : publicBlock.Valid) (hist : Hist) (draws : Slice field.Fp2) (drawCount : 19 ≤ draws.val.length)
    (matrix : Slice I8) (multipliers : Slice U64)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      (wpMatQ layer publicBlock) (wpCoefQ layer publicBlock)) :
    ∃ out, row_tables.slot5_table matrix multipliers draws = ok (.Ok out) ∧
      out.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 5 hist (draws.val.map toWord) 0 := by
  exact wide_table_matches matrix multipliers draws drawCount _ _ _ placed (wp_padMat_length 12 12 _)
    (wp_padMat_range 12 12 _ (wp_wqE_range layer publicBlock valid)) (wp_padVec_length 12 _)
    (wp_padVec_range 12 _ (fun _ => valid.mq _))
    (wp_shdU1_fold5 layer publicBlock hist (draws.val.map toWord) true valid (shieldShape layer).nG)

theorem native_slot7_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (valid : publicBlock.Valid) (hist : Hist) (draws : Slice field.Fp2) (drawCount : draws.val.length = 10)
    (matrix : Slice I8) (multipliers : Slice U64)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      (wpMatV layer publicBlock) (wpCoefV layer publicBlock)) :
    ∃ out, row_tables.slot7_table matrix multipliers draws = ok (.Ok out) ∧
      out.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 7 hist (draws.val.map toWord) 0 := by
  have width : 10 < System.Platform.numBits := by rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
  have rows : (1024#usize).val = 2 ^ 10 := by scalar_tac
  have safe : (1024#usize).val ≤ wfBound := by rw [rows]; decide +kernel
  have point := narrow_draws (draws.val.map toWord) (by simpa only [List.length_map] using drawCount)
  have mode := wp_shdU1_fold7 layer publicBlock hist (draws.val.map toWord) true valid (shieldShape layer).nG
  exact fold_for_public_table 1024#usize 10 rows width safe matrix multipliers draws drawCount _ _ _ placed
    (wp_padMat_length 10 12 _) (wp_padMat_range 10 12 _ (wp_wvE_range layer publicBlock valid))
    (wp_padVec_length 10 _) (wp_padVec_range 10 _ (fun _ => valid.mv _))
    (by rw [← point] at mode; exact mode)

theorem native_slot10_public (layer : ShieldLayer) (publicBlock : ZK60.Block.BlockPublic (shieldShape layer))
    (valid : publicBlock.Valid) (hist : Hist) (draws : Slice field.Fp2) (drawCount : 19 ≤ draws.val.length)
    (matrix : Slice I8) (multipliers : Slice U64)
    (placed : WeightsPlaced (matrix.val.map IScalar.val) (multipliers.val.map UScalar.val)
      (wpMatO layer publicBlock) (wpCoefO layer publicBlock)) :
    ∃ out, row_tables.slot10_table matrix multipliers draws = ok (.Ok out) ∧
      out.val.map toWord = pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock)
        (shieldShape layer).nG 10 hist (draws.val.map toWord) 0 := by
  exact wide_table_matches matrix multipliers draws drawCount _ _ _ placed (wp_padMat_length 12 12 _)
    (wp_padMat_range 12 12 _ (wp_woE_range layer publicBlock valid)) (wp_padVec_length 12 _)
    (wp_padVec_range 12 _ (wp_moE_le layer publicBlock valid))
    (wp_shdU1_fold10 layer publicBlock hist (draws.val.map toWord) true valid (shieldShape layer).nG)

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.native_slot5_public
#print axioms SlotVerify.WeightFold.Native.native_slot7_public
#print axioms SlotVerify.WeightFold.Native.native_slot10_public
