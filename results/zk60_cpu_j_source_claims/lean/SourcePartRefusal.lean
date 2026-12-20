import SourcePartCheck

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open SlotIrEval (toWord)
open ZK60.B6b.TowerExec (canon)

/-- Every failed part guard returns a Rust refusal. The outer result remains defined. -/
theorem native_check_data_refuses (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (rejected : ¬ partReady layout part evaluation) :
    ∃ reason, source_prepare.check_data_part layout part evaluation = ok (.Err reason) := by
  by_cases logFits : part.log_size.val < Usize.numBits
  · have platform : part.log_size.val < System.Platform.numBits := by
      simpa only [Usize.numBits, UScalarTy.Usize_numBits_eq] using logFits
    have widthOk : ¬ System.Platform.numBits ≤ part.log_size.val := Nat.not_le.mpr platform
    obtain ⟨length, sizeRun, sizeValue⟩ := usize_span part.log_size logFits
    have arithmetic := Usize.checked_add_bv_spec part.offset length
    cases endpointRun : Usize.checked_add part.offset length with
    | none =>
      exact ⟨.Bounds, by simp [source_prepare.check_data_part, lift, widthOk, sizeRun, endpointRun]⟩
    | some endpoint =>
      rw [endpointRun] at arithmetic
      have endpointValue : endpoint.val = part.offset.val + length.val := arithmetic.2.1
      by_cases endpointFits : endpoint.val ≤ layout.message_words.val
      · let expected := if evaluation then part.log_size else 0#usize
        by_cases sameLength : part.point.len = expected
        · cases coefficient : canon (toWord part.coefficient) with
          | false =>
            refine ⟨.NonCanonical, ?_⟩
            cases evaluation <;> simp only [expected, ↓reduceIte, Bool.false_eq_true] at sameLength
            all_goals simp [source_prepare.check_data_part, lift, widthOk, sizeRun, endpointRun,
              endpointFits, sameLength, native_source_canon, coefficient]
          | true =>
            have bitLimit : System.Platform.numBits ≤ 64 := by
              rcases System.Platform.numBits_eq with h | h <;> omega
            have logBound : part.log_size.val < 64 := Nat.lt_of_lt_of_le platform bitLimit
            have inside : part.offset.val + 2 ^ part.log_size.val ≤ layout.message_words.val := by
              rwa [← sizeValue, ← endpointValue]
            have pointArity : part.point.val.length = if evaluation then part.log_size.val else 0 := by
              have same := congrArg UScalar.val sameLength
              cases evaluation <;> exact same
            have invalid : (part.point.val.map toWord).all canon = false := by
              apply Bool.of_not_eq_true
              intro valid
              exact rejected ⟨logBound, inside, pointArity, coefficient, valid⟩
            have scan := point_scan part.point length 0#usize (by simp)
            have scanReject : source_prepare.check_data_part_loop part.point length 0#usize = ok (.Err .NonCanonical) := by
              simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, invalid, Bool.false_eq_true, ↓reduceIte] using scan
            refine ⟨.NonCanonical, ?_⟩
            cases evaluation <;> simp only [expected, ↓reduceIte, Bool.false_eq_true] at sameLength
            all_goals simp [source_prepare.check_data_part, lift, widthOk, sizeRun, endpointRun,
              endpointFits, sameLength, native_source_canon, coefficient, scanReject]
        · have numeric : part.point.val.length ≠ expected.val := fun equal => sameLength (UScalar.eq_of_val_eq equal)
          refine ⟨.Arity, ?_⟩
          cases evaluation with
          | false =>
            have nonempty : part.point.val ≠ [] := by
              intro empty
              apply numeric
              rw [empty]
              rfl
            simp [source_prepare.check_data_part, lift, widthOk, sizeRun, endpointRun, endpointFits, nonempty]
          | true =>
            have wrongLength : part.point.val.length ≠ part.log_size.val := numeric
            simp [source_prepare.check_data_part, lift, widthOk, sizeRun, endpointRun, endpointFits, wrongLength]
      · exact ⟨.Bounds, by simp [source_prepare.check_data_part, lift, widthOk, sizeRun, endpointRun, endpointFits]⟩
  · have platform : System.Platform.numBits ≤ part.log_size.val := by
      have width := Nat.le_of_not_gt logFits
      simpa only [Usize.numBits, UScalarTy.Usize_numBits_eq] using width
    exact ⟨.Geometry, by simp [source_prepare.check_data_part, lift, platform]⟩

end ClaimSource

#print axioms ClaimSource.native_check_data_refuses
