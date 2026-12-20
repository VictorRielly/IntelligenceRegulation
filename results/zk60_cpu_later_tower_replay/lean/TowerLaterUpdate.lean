import TowerLaterUpdateData
import TowerFirstWeightModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 180000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (Shp addPrefix vadd maskTargetAdd laterWeights)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (vadd_length)
open SlotIrEval (toWord fromWord toWord_fromWord spec_success)
open private TowerBatch.checked_add from TowerBatchAssemble
open private TowerTerm.mask_target_length from TowerFirstWeightModel

theorem update_weights_refines (weights coefficients point : Slice field.Fp2)
    (width pads : Usize) (source : Shp) (message : coefficients.length = width.val)
    (widthModel : width.val = source.width) (padModel : pads.val = source.pads)
    (scalar epsilon : field.Fp2) (bits : point.length < Usize.numBits)
    (capacity : width.val + pads.val + (1 + 2 * point.length) ≤ weights.length) :
    ∃ out, later_rung.update_weights weights coefficients point width pads scalar epsilon = ok (.Ok (), out) ∧
      out.length = weights.length ∧
      out.val.map toWord = laterWeights source (weights.val.map toWord) (coefficients.val.map toWord)
        (point.val.map toWord) (toWord scalar) (toWord epsilon) := by
  have bound : weights.length ≤ Usize.max := weights.length_ineq
  have same : coefficients.len = width := UScalar.eq_of_val_eq message
  have pointBits : ¬ UScalar.cast .Usize core.num.Usize.BITS ≤ point.len := by
    change ¬ (UScalar.cast .Usize core.num.Usize.BITS).val ≤ point.length
    rw [TowerTerm.usize_bits_cast_value]
    exact Nat.not_le.mpr bits
  obtain ⟨start, startRan, startVal⟩ := TowerBatch.checked_add width pads (by omega)
  obtain ⟨twice, twiceRan, twiceVal⟩ := spec_success (Usize.mul_spec (x := 2#usize) (y := point.len)
    (by change 2 * point.length ≤ Usize.max; omega))
  change twice.val = 2 * point.length at twiceVal
  obtain ⟨extent, extentRan, extentVal⟩ := spec_success (Usize.add_spec (x := 1#usize) (y := twice)
    (by change 1 + twice.val ≤ Usize.max; omega))
  change extent.val = 1 + twice.val at extentVal
  obtain ⟨finish, finishRan, finishVal⟩ := TowerBatch.checked_add start extent (by omega)
  have inside : ¬ finish > weights.len := by change ¬ weights.length < finish.val; omega
  let scaled := fromWord ((toWord scalar).mul (toWord epsilon))
  obtain ⟨updated, updatedRan, updatedLength, updatedView⟩ :=
    update_data_refines weights coefficients scaled (by omega)
  let range : core.ops.range.Range Usize := ⟨start, finish⟩
  have boundsStart : range.start ≤ range.end := by change start.val ≤ finish.val; omega
  have boundsEnd : range.end ≤ updated.length := by change finish.val ≤ updated.length; omega
  obtain ⟨⟨oldMask, putMask⟩, maskRead, maskValue, maskSize, mergeBack⟩ := spec_success
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec range updated boundsStart boundsEnd)
  have exactSize : oldMask.length = 1 + 2 * point.length := by
    change oldMask.length = finish.val - start.val at maskSize
    omega
  obtain ⟨newMask, maskRan, _, maskView⟩ := TowerTerm.add_mask_target_refines oldMask point scalar exactSize
  refine ⟨putMask newMask, ?_, ?_, ?_⟩
  · have split : core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨start, finish⟩ updated =
        ok (oldMask, putMask) := maskRead
    simp (config := { zetaHave := true }) only
      [later_rung.update_weights, same, bne_self_eq_false, Bool.false_eq_true, ite_false,
      lift, bind_ok, bind_tc_ok, pointBits, startRan, twiceRan, extentRan, finishRan,
      core.option.Option.ok_or_some, core.result.Result.Insts.CoreOpsTry.branch, inside, SlotIrEval.mul_run,
      updatedRan, core.slice.index.Slice.index_mut, split, scaled]
    change (do let updatedMask ← outgoing_weights.add_mask_target oldMask point scalar
               ok (core.result.Result.Ok (), putMask updatedMask)) = _
    simp only [maskRan, bind_tc_ok]
  · rw [mergeBack, Slice.length, Slice.setSlice!_val, List.length_setSlice!]
    exact updatedLength
  · let delta := maskTargetAdd (point.val.map toWord) (toWord scalar)
    let words := updated.val.map toWord
    have amount : delta.length = 1 + 2 * point.length := by
      simpa only [delta, List.length_map, Slice.length] using
        TowerTerm.mask_target_length (point.val.map toWord) (toWord scalar)
    have sliceEq : oldMask.val.map toWord = (words.drop start.val).take delta.length := by
      rw [maskValue]
      simp only [range, words, List.slice, List.map_take, List.map_drop]
      have span : finish.val - start.val = delta.length := by rw [amount]; omega
      rw [span]
    have enough : delta.length ≤ (words.drop start.val).length := by
      have wordsLength : words.length = weights.length := by
        simpa only [words, List.length_map, Slice.length] using updatedLength
      rw [List.length_drop, wordsLength, amount]
      omega
    have sameMaskLength : (vadd ((words.drop start.val).take delta.length) delta).length = delta.length := by
      simp only [vadd_length, List.length_take, Nat.min_eq_left enough, Nat.min_self]
    have stage : (putMask newMask).val.map toWord =
        words.take start.val ++ addPrefix (words.drop start.val) delta := by
      have rendered : newMask.val.map toWord = vadd (oldMask.val.map toWord) delta := maskView
      rw [mergeBack, Slice.setSlice!_val, List.map_setSlice!, rendered, sliceEq]
      change words.setSlice! start.val (vadd ((words.drop start.val).take delta.length) delta) = _
      have full : delta.length ≤ words.length - start.val := by simpa only [List.length_drop] using enough
      simp only [range, List.setSlice!, sameMaskLength, Nat.min_eq_left full, List.take_of_length_le
        (by rw [sameMaskLength]), addPrefix, List.drop_drop, Nat.add_comm, List.append_assoc]
    have sourceStart : start.val = source.width + source.pads := by rw [startVal, widthModel, padModel]
    rw [stage, sourceStart]
    simp only [laterWeights, words, updatedView, List.map_map, Function.comp_def, toWord_fromWord, scaled, delta]

#print axioms update_weights_refines

end TowerLater
