import SourceChecks
import SourceChunk

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.B6b.TowerExec (canon)
open SlotIrEval (toWord)

def partReady (layout : batch_claims.ClaimLayout) (part : accumulator.Part) (evaluation : Bool) : Prop :=
  part.log_size.val < 64 ∧
    part.offset.val + 2 ^ part.log_size.val ≤ layout.message_words.val ∧
    part.point.val.length = (if evaluation then part.log_size.val else 0) ∧
    canon (toWord part.coefficient) = true ∧ (part.point.val.map toWord).all canon = true

/-- A native word shift yields the exact cube size when the exponent fits the word. -/
theorem usize_span (log : Usize) (fit : log.val < Usize.numBits) :
    ∃ length, (1#usize : Usize) <<< log = ok length ∧ length.val = 2 ^ log.val := by
  have inPlatform : log.val < System.Platform.numBits := by
    simpa [Usize.numBits, UScalarTy.Usize_numBits_eq] using fit
  obtain ⟨length, computed, modular, _⟩ := SlotIrEval.spec_success (Usize.ShiftLeft_spec 1#usize log inPlatform)
  refine ⟨length, computed, ?_⟩
  have small : 2 ^ log.val < Usize.size := by
    rw [Usize.size]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) fit
  rw [modular, Nat.shiftLeft_eq]
  change (1 * 2 ^ log.val) % Usize.size = _
  rw [Nat.one_mul, Nat.mod_eq_of_lt small]

private theorem checked_cube_end (offset length message : Usize) (inside : offset.val + length.val ≤ message.val) :
    ∃ endpoint, Usize.checked_add offset length = some endpoint ∧ endpoint.val = offset.val + length.val := by
  have spec := Usize.checked_add_bv_spec offset length
  cases computed : Usize.checked_add offset length with
  | none =>
    rw [computed] at spec
    change Usize.max < offset.val + length.val at spec
    have bounded : message.val ≤ Usize.max := by
      simpa only [UScalar.rMax_eq_max, UScalar.max, Usize.max, Usize.numBits] using message.hrBounds
    omega
  | some endpoint =>
    rw [computed] at spec
    exact ⟨endpoint, rfl, spec.2.1⟩

/-- Accepted data parts use the same cube length and coordinate checks as the Lean source model. -/
theorem native_check_data_accepts (layout : batch_claims.ClaimLayout) (part : accumulator.Part)
    (evaluation : Bool) (ready : partReady layout part evaluation) :
    ∃ length, source_prepare.check_data_part layout part evaluation = ok (.Ok length) ∧
      length.val = 2 ^ part.log_size.val := by
  obtain ⟨_, within, arity, coefficient, points⟩ := ready
  have space : layout.message_words.val < 2 ^ Usize.numBits := by
    rw [Usize.numBits]
    exact layout.message_words.hBounds
  have logFits : part.log_size.val < Usize.numBits := by
    by_contra! tooLarge
    have powered := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) tooLarge
    exact (Nat.not_lt_of_ge (Nat.le_trans powered (by omega))) space
  have notBeyond : ¬ System.Platform.numBits ≤ part.log_size.val := by
    rw [← UScalarTy.Usize_numBits_eq, ← Usize.numBits]
    omega
  obtain ⟨length, sizeRun, sizeValue⟩ := usize_span part.log_size logFits
  obtain ⟨endpoint, endRun, endValue⟩ := checked_cube_end part.offset length layout.message_words (by rwa [sizeValue])
  have nativeInside : endpoint.val ≤ layout.message_words.val := by
    rwa [endValue, sizeValue]
  have sameLength : alloc.vec.Vec.len part.point = (if evaluation then part.log_size else 0#usize) := by
    apply UScalar.eq_of_val_eq
    cases evaluation with
    | false => exact arity
    | true => exact arity
  have scan := point_scan part.point length 0#usize (by simp)
  have scanGood : source_prepare.check_data_part_loop part.point length 0#usize = ok (.Ok length) := by
    simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, points, ↓reduceIte] using scan
  refine ⟨length, ?_, sizeValue⟩
  cases evaluation <;> simp [source_prepare.check_data_part, lift, notBeyond, sizeRun, endRun,
    nativeInside, sameLength, native_source_canon, coefficient, scanGood]

end ClaimSource

#print axioms ClaimSource.usize_span
#print axioms ClaimSource.native_check_data_accepts
