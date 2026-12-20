import SourceChecks
import ZK60Formal.ExecBlockVerify

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace ClaimSource

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp Fp2)
open ZK60.Exec.Block (fp2U)
open ZK60.B6b.TowerExec (canon)
open SlotIrEval (toWord fromWord toWord_fromWord)

private theorem word_u : toWord field.Fp2.U = fp2U := by decide +kernel

private theorem zero_word_eq (word : Fp2) : word.isZero = decide (word = Fp2.zero) := by
  rcases word with ⟨⟨low⟩, ⟨high⟩⟩
  simp only [Fp2.isZero, Fp2.zero, Fp.zero, Fp2.mk.injEq, Fp.mk.injEq]
  by_cases lowZero : low = 0 <;> by_cases highZero : high = 0 <;> simp [lowZero, highZero]

/-- The imaginary mask coefficient is the real coefficient multiplied by the field's `u`. -/
theorem native_mask_coefficients (re im : field.Fp2) :
    source_prepare.mask_coefficients_match re im =
      ok (canon (toWord re) && decide (toWord re ≠ Fp2.zero ∧ toWord im = (toWord re).mul fp2U)) := by
  cases canonical : canon (toWord re) with
  | false => simp [source_prepare.mask_coefficients_match, native_source_canon, canonical]
  | true =>
    by_cases zero : toWord re = Fp2.zero
    · simp [source_prepare.mask_coefficients_match, native_source_canon, SlotVerify.is_zero_run, zero_word_eq, zero]
    · simp [source_prepare.mask_coefficients_match, native_source_canon, canonical, SlotVerify.is_zero_run, zero_word_eq,
        zero, SlotIrEval.mul_run, SlotVerify.eq_run, toWord_fromWord, word_u]

end ClaimSource

#print axioms ClaimSource.native_mask_coefficients
