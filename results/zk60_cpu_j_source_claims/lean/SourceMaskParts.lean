import SourcePartCheck
import SourcePointMatch
import SiteArithmetic

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open private bounded_word from SiteArithmetic

def maskPartsOk (main re im : accumulator.Part) (legacyLog legacyWidth : Nat) : Prop :=
  let width := min main.log_size.val legacyLog
  let column := if main.log_size.val < legacyLog then main.offset.val % legacyWidth else 0
  re.offset.val % legacyWidth = column ∧
    im.offset.val = re.offset.val + legacyWidth ∧ re.log_size.val = width ∧ im.log_size.val = width ∧
    main.point.val.length = main.log_size.val ∧
    re.point.val.map toWord = (main.point.val.map toWord).drop (main.log_size.val - width) ∧
    im.point.val.map toWord = re.point.val.map toWord ∧ column + 2 ^ width ≤ legacyWidth

instance (main re im : accumulator.Part) (legacyLog legacyWidth : Nat) :
    Decidable (maskPartsOk main re im legacyLog legacyWidth) := by
  unfold maskPartsOk
  infer_instance

private theorem guard_bool (p : Prop) [Decidable p] (b : Bool) :
    (if p then ok b else (ok false : Result Bool)) = ok (decide p && b) := by
  by_cases h : p <;> simp [h]

private theorem subcolumn_view (main : accumulator.Part) (legacyLog legacyWidth : Usize) (positive : legacyWidth.val ≠ 0) :
    ∃ column, (if main.log_size < legacyLog then main.offset % legacyWidth else ok 0#usize) = ok column ∧
      column.val = (if main.log_size.val < legacyLog.val then main.offset.val % legacyWidth.val else 0) := by
  by_cases short : main.log_size.val < legacyLog.val
  · obtain ⟨result, ran, view⟩ := SlotIrEval.spec_success (Usize.rem_spec main.offset (y := legacyWidth) positive)
    exact ⟨result, (ite_eq_left (show main.log_size < legacyLog from short)).trans ran,
      view.trans (ite_eq_left short).symm⟩
  · exact ⟨0#usize, ite_eq_right (show ¬ main.log_size < legacyLog from short), (ite_eq_right short).symm⟩

/-- Legacy subcolumns, mask offsets, and both point tails are checked exactly. -/
theorem native_mask_parts (main re im : accumulator.Part) (legacyLog legacyWidth : Usize)
    (logFits : legacyLog.val < Usize.numBits) (positive : legacyWidth.val ≠ 0) :
    source_prepare.mask_parts_match main re im legacyLog legacyWidth =
      ok (decide (maskPartsOk main re im legacyLog.val legacyWidth.val)) := by
  let tailLog := core.cmp.impls.OrdUsize.min main.log_size legacyLog
  have tailValue : tailLog.val = min main.log_size.val legacyLog.val := core.cmp.impls.OrdUsize.min_val _ _
  have tailFits : tailLog.val < Usize.numBits := by rw [tailValue]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) logFits
  have leMain : tailLog.val ≤ main.log_size.val := by rw [tailValue]; exact Nat.min_le_left _ _
  obtain ⟨column, columnRun, columnValue⟩ := subcolumn_view main legacyLog legacyWidth positive
  obtain ⟨span, spanRun, spanValue⟩ := usize_span tailLog tailFits
  dsimp only [tailLog] at spanRun
  obtain ⟨realColumn, realRun, realValue⟩ := SlotIrEval.spec_success (Usize.rem_spec re.offset (y := legacyWidth) positive)
  have strideRan := native_stride_eq re.offset legacyWidth im.offset
  by_cases mainArity : main.point.val.length = main.log_size.val
  · have mainLen : main.point.len = main.log_size := UScalar.eq_of_val_eq mainArity
    obtain ⟨start, startRun, startValue, _⟩ := SlotIrEval.spec_success
      (Usize.sub_spec (x := main.log_size) (y := tailLog) leMain)
    dsimp only [tailLog] at startRun
    have mainPoint : start.val ≤ (alloc.vec.Vec.deref main.point).val.length := by
      simp [alloc.vec.Vec.deref, mainArity, startValue]
    have reTail := native_point_has_tail (alloc.vec.Vec.deref main.point) (alloc.vec.Vec.deref re.point) start mainPoint
    have imTail := native_point_has_tail (alloc.vec.Vec.deref re.point) (alloc.vec.Vec.deref im.point) 0#usize (by simp)
    have endpointSpec := Usize.checked_add_bv_spec column span
    cases addition : Usize.checked_add column span with
    | none =>
      rw [addition] at endpointSpec
      have tooWide : ¬ (if main.log_size.val < legacyLog.val then main.offset.val % legacyWidth.val else 0) +
          2 ^ min main.log_size.val legacyLog.val ≤ legacyWidth.val := by
        rw [← columnValue, ← tailValue, ← spanValue]
        exact Nat.not_le_of_gt (lt_of_le_of_lt (bounded_word legacyWidth) endpointSpec)
      simp only [source_prepare.mask_parts_match, lift, bind_ok, columnRun, spanRun, addition, realRun,
        strideRan, mainLen, ↓reduceIte, startRun, reTail, imTail, guard_bool]
      simp [maskPartsOk, tooWide, mainArity]
    | some endpoint =>
      rw [addition] at endpointSpec
      have spanEq : endpoint.val = (if main.log_size.val < legacyLog.val then main.offset.val % legacyWidth.val else 0) +
          2 ^ min main.log_size.val legacyLog.val := by
        rw [← columnValue, ← tailValue, ← spanValue]
        exact endpointSpec.2.1
      simp only [source_prepare.mask_parts_match, lift, bind_ok, columnRun, spanRun, addition, realRun,
        strideRan, mainLen, ↓reduceIte, startRun, reTail, imTail, guard_bool]
      simp [maskPartsOk, tailValue, spanEq, columnValue, realValue, startValue, alloc.vec.Vec.deref,
        UScalar.eq_equiv, mainArity]
  · have notSameLen : main.point.len ≠ main.log_size := fun eq => mainArity (congrArg UScalar.val eq)
    cases addition : Usize.checked_add column span <;>
      simp only [source_prepare.mask_parts_match, lift, bind_ok, columnRun, spanRun, addition, realRun,
        strideRan, notSameLen, ↓reduceIte, guard_bool] <;>
      simp [maskPartsOk, mainArity]

end ClaimSource

#print axioms ClaimSource.native_mask_parts
