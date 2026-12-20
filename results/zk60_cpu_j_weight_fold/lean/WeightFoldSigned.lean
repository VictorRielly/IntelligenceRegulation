import WeightFoldModel
import WeightFoldField
import SlotIrEval.Loop

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.WeightFold.Native

open Aeneas Aeneas.Std Result slot_weight_fold
open ZK60.Exec (Fp wfReduce)
open SlotIrEval (spec_success)
open D102.FieldBridge (ofExecFp toExecFp toExecFp_ofExecFp)

theorem reduce_signed_runs (total : I128) :
    weight_fold.reduce_signed total = ok (ofExecFp (wfReduce total.val)) := by
  by_cases zero : total = 0#i128
  · subst total
    simp only [weight_fold.reduce_signed, ↓reduceIte, IScalar.ofInt_val_eq, wfReduce]
    rw [field.Fp.ZERO]
    rfl
  have notZero : total.val ≠ 0 := by
    intro eq
    apply zero
    apply IScalar.eq_of_val_eq
    simpa using eq
  by_cases negative : total < 0#i128
  · have signed : total.val < 0 := by
      change total.val < (0#i128).val at negative
      simpa using negative
    have addFits : IScalar.min .I128 ≤ total.val + (1#i128).val ∧
        total.val + (1#i128).val ≤ IScalar.max .I128 := by scalar_tac
    obtain ⟨next, added, nextVal⟩ := spec_success (IScalar.add_spec addFits.1 addFits.2)
    have nextV : next.val = total.val + 1 := by simpa using nextVal
    have bound : IScalar.min .I128 ≤ total.val := by rw [IScalar.min]; exact total.hBounds.1
    have notMin : next.val ≠ IScalar.min .I128 := by
      omega
    obtain ⟨flipped, negated, flippedVal⟩ := spec_success (HNeg.hNeg.step next notMin)
    have castFits : 0 ≤ flipped.val ∧ flipped.val ≤ UScalar.max .U128 := by scalar_tac
    obtain ⟨raw, casted, rawVal⟩ := spec_success (IScalar.hcast_inBounds_spec .U128 flipped castFits)
    have fits : raw.val + (1#u128).val ≤ UScalar.max .U128 := by scalar_tac
    obtain ⟨magnitude, incremented, asMagnitude⟩ := spec_success (UScalar.add_spec fits)
    have one : (1#u128).val = 1 := by scalar_tac
    have flippedV : flipped.val = -next.val := flippedVal
    have rawV : (raw.val : Int) = flipped.val := rawVal
    have magnitudeV : magnitude.val = raw.val + 1 := by rw [asMagnitude, one]
    have absVal : magnitude.val = total.val.natAbs := by omega
    simp only [weight_fold.reduce_signed, zero, negative, ↓reduceIte, added, negated, casted, incremented,
      fp_reduce_run, fp_sub_run, bind_ok, fp_zero_word, absVal, toExecFp_ofExecFp, wfReduce, notZero, signed]
  · have signed : 0 ≤ total.val := by
      change ¬ total.val < (0#i128).val at negative
      simpa using Int.le_of_not_gt negative
    have castFits : 0 ≤ total.val ∧ total.val ≤ UScalar.max .U128 := by scalar_tac
    obtain ⟨magnitude, casted, asMagnitude⟩ := spec_success (IScalar.hcast_inBounds_spec .U128 total castFits)
    have absVal : magnitude.val = total.val.natAbs := by omega
    simp only [weight_fold.reduce_signed, zero, negative, ↓reduceIte, casted, fp_reduce_run, bind_ok, absVal,
      wfReduce, notZero, Int.not_lt_of_ge signed]

end SlotVerify.WeightFold.Native

#print axioms SlotVerify.WeightFold.Native.reduce_signed_runs
