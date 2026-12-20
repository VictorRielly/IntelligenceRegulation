import TowerMaskTarget
import TowerBatchAssemble

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

namespace TowerTerm

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (maskTargetAdd vadd)
open SlotIrEval (toWord fromWord toWord_fromWord spec_success)
open private TowerBatch.checked_add from TowerBatchAssemble

def targetWeightsModel (weights : List Fp2) (width pads : Nat) (point : List Fp2)
    (terms : List batch_claims.WeightedClaimTerm) (scalar epsilon : Fp2) : List Fp2 :=
  let message := (mergeWords (terms.map (preparedModel point (scalar.mul epsilon)))).foldl modelApply
    (weights.take width)
  let updated := weights.setSlice! 0 message
  let maskAt := width + pads
  let maskEnd := maskAt + (1 + 2 * point.length)
  updated.setSlice! maskAt (vadd (updated.slice maskAt maskEnd) (maskTargetAdd point scalar))

theorem apply_first_targets_refines (weights point : Slice field.Fp2) (width pads : Usize)
    (terms : Slice batch_claims.WeightedClaimTerm) (scalar epsilon : field.Fp2)
    (capacity : width.val + pads.val + (1 + 2 * point.length) ≤ weights.length)
    (bits : point.length ≤ Usize.numBits) (valid : ∀ t ∈ terms.val, inputFits width.val t) :
    ∃ out, outgoing_weights.apply_first_batch_targets weights width pads point terms scalar epsilon =
      ok (.Ok (), out) ∧ out.length = weights.length ∧
      out.val.map toWord =
        targetWeightsModel (weights.val.map toWord) width.val pads.val
          (point.val.map toWord) terms.val (toWord scalar) (toWord epsilon) := by
  have limit : weights.length ≤ Usize.max := weights.length_ineq
  obtain ⟨start, startRan, startVal⟩ := TowerBatch.checked_add width pads (by omega)
  obtain ⟨twice, twiceRan, twiceVal⟩ := spec_success
    (Usize.mul_spec (x := 2#usize) (y := point.len) (by change 2 * point.length ≤ Usize.max; omega))
  change twice.val = 2 * point.length at twiceVal
  obtain ⟨extent, extentRan, extentVal⟩ := spec_success
    (Usize.add_spec (x := 1#usize) (y := twice) (by change 1 + twice.val ≤ Usize.max; omega))
  change extent.val = 1 + twice.val at extentVal
  obtain ⟨finish, finishRan, finishVal⟩ := TowerBatch.checked_add start extent (by omega)
  have below : finish.val ≤ weights.length := by omega
  have pointFits : ¬ point.len > UScalar.cast .Usize core.num.Usize.BITS := by
    change ¬ (UScalar.cast .Usize core.num.Usize.BITS).val < point.length
    rw [usize_bits_cast_value]
    exact Nat.not_lt.mpr bits
  have fits : ¬ finish > weights.len := by
    change ¬ weights.length < finish.val
    exact Nat.not_lt.mpr below
  let nativeScale := fromWord ((toWord scalar).mul (toWord epsilon))
  let msgRange : core.ops.range.RangeTo Usize := ⟨width⟩
  have msgFits : msgRange.end ≤ weights.length := by change width.val ≤ weights.length; omega
  obtain ⟨⟨message, putMessage⟩, ranMessage, msgValue, msgSize, msgBack⟩ :=
    spec_success (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec msgRange weights msgFits)
  have widthMatches : message.length = width.val := msgSize
  obtain ⟨messageOut, added, _, messageModel⟩ := add_identical_terms_refines message point terms nativeScale
    bits (by simpa only [widthMatches] using valid)
  let intermediate := putMessage messageOut
  have intermediateSize : intermediate.length = weights.length := by
    change (putMessage messageOut).val.length = weights.length
    rw [msgBack, List.length_setSlice!]
  let maskRange : core.ops.range.Range Usize := ⟨start, finish⟩
  have fitsStart : maskRange.start ≤ maskRange.end := by change start.val ≤ finish.val; omega
  have fitsEnd : maskRange.end ≤ intermediate.length := by change finish.val ≤ intermediate.length; omega
  obtain ⟨⟨mask, putMask⟩, ranMask, maskValue, maskSize, maskBack⟩ :=
    spec_success (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec maskRange intermediate fitsStart fitsEnd)
  have exactMaskSize : mask.length = 1 + 2 * point.length := by
    change mask.length = finish.val - start.val at maskSize
    omega
  obtain ⟨maskOut, ranUpdate, _, maskModel⟩ := add_mask_target_refines mask point scalar exactMaskSize
  refine ⟨putMask maskOut, ?_, ?_, ?_⟩
  · have ranPrefix : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨width⟩ weights =
        ok (message, putMessage) := ranMessage
    have suffix : core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨start, finish⟩ intermediate =
        ok (mask, putMask) := ranMask
    simp only [outgoing_weights.apply_first_batch_targets, lift, bind_ok, pointFits,
      startRan, twiceRan, extentRan, finishRan, core.option.Option.ok_or_some,
      core.result.Result.Insts.CoreOpsTry.branch, fits, ↓reduceIte, SlotIrEval.mul_run,
      core.slice.index.Slice.index_mut, ranPrefix]
    change (do
      let (r, data) ← merged_terms.add_identical_terms message terms point nativeScale
      match r with
      | .Ok _ => do
        let (mask, close) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut maskRange (putMessage data)
        let finished ← outgoing_weights.add_mask_target mask point scalar
        ok ((.Ok () : core.result.Result Unit outgoing_weights.Refusal), close finished)
      | .Err _ => ok ((.Err .Term : core.result.Result Unit outgoing_weights.Refusal), putMessage data)) = _
    simp only [added, bind_tc_ok, ← show intermediate = putMessage messageOut from rfl, maskRange, suffix, ranUpdate]
  · rw [maskBack, Slice.length, Slice.setSlice!_val, List.length_setSlice!]
    exact intermediateSize
  · have mappedMessage : message.val.map toWord = (weights.val.map toWord).take width.val := by
      rw [msgValue]
      simp [msgRange, List.slice, List.map_take]
    have afterMessage : intermediate.val.map toWord = (weights.val.map toWord).setSlice! 0
        ((mergeWords (terms.val.map (preparedModel (point.val.map toWord) ((toWord scalar).mul (toWord epsilon))))).foldl
          modelApply ((weights.val.map toWord).take width.val)) := by
      change (putMessage messageOut).val.map toWord = _
      rw [msgBack, List.map_setSlice!, messageModel, mappedMessage, toWord_fromWord]
    have mappedMask : mask.val.map toWord = (intermediate.val.map toWord).slice start.val finish.val := by
      rw [maskValue]
      simp [maskRange, List.slice, List.map_take, List.map_drop]
    rw [maskBack, Slice.setSlice!_val, List.map_setSlice!, maskModel, mappedMask, afterMessage]
    simp only [targetWeightsModel, maskRange, startVal, finishVal, extentVal, twiceVal, List.length_map]

#print axioms apply_first_targets_refines

end TowerTerm
