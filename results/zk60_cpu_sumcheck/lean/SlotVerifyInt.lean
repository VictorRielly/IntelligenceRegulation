import SlotVerifyField

set_option autoImplicit false

namespace SlotVerify

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Fp P64)
open D102.FieldBridge (ofExecFp)

private theorem word_of_val (word : Std.U64) (n : Nat) (h : word.val = n) :
    UInt64.ofBitVec word.bv = UInt64.ofNat n := by
  have hn : n < 2 ^ 64 := h ▸ word.bv.isLt
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  exact h

theorem index_word (i : Std.Usize) :
    UInt64.ofBitVec (UScalar.cast .U64 i).bv = UInt64.ofNat i.val := by
  have sizes : UScalarTy.Usize.numBits ≤ UScalarTy.U64.numBits := by
    change System.Platform.numBits ≤ 64
    rcases System.Platform.numBits_eq with h | h <;> omega
  exact word_of_val _ _ (UScalar.cast_val_mod_pow_greater_numBits_eq .U64 i sizes)

private theorem modulusValue : field.P.val = P64.toNat := by rw [field.P]; decide
private theorem modulusPositive : 0 < field.P.val := by rw [modulusValue]; decide

private theorem residueSub (rem total : Std.U64) (hrem : rem.val ≤ field.P.val)
    (hval : total.val = field.P.val - rem.val) :
    UInt64.ofBitVec total.bv = P64 - UInt64.ofBitVec rem.bv := by
  apply UInt64.toNat_inj.mp
  have hle : UInt64.ofBitVec rem.bv ≤ P64 := by
    change (UInt64.ofBitVec rem.bv).toNat ≤ P64.toNat
    rw [UInt64.toNat_ofBitVec, ← modulusValue]
    exact hrem
  rw [UInt64.toNat_sub_of_le _ _ hle]
  change total.val = P64.toNat - rem.val
  rw [← modulusValue]
  exact hval

theorem fp_from_i64 (v : Std.I64) : field.Fp.from_i64 v = ok (ofExecFp (Fp.fromI64 v.val)) := by
  unfold field.Fp.from_i64 Fp.fromI64
  by_cases pos : 0 ≤ v.val
  · have sign : v ≥ 0#i64 := by change v.val ≥ 0; exact pos
    obtain ⟨raw, cast, rawVal⟩ := spec_success (IScalar.hcast_inBounds_spec .U64 v (by scalar_tac))
    have hword := word_of_val raw v.val.toNat (by omega)
    rw [ite_eq_left sign, ite_eq_left pos, cast, bind_ok, fp_new, hword]
  · have sign : ¬ v ≥ 0#i64 := by change ¬ v.val ≥ 0; exact pos
    obtain ⟨wide, castWide, wideVal⟩ := spec_success (IScalar.cast_inBounds_spec .I128 v (by scalar_tac))
    obtain ⟨magnitude, negated, magnitudeVal⟩ := spec_success (IScalar.neg_step wide (by scalar_tac))
    obtain ⟨raw, castRaw, rawVal⟩ := spec_success (IScalar.hcast_inBounds_spec .U64 magnitude (by scalar_tac))
    obtain ⟨rem, modRun, modVal⟩ := spec_success (UScalar.rem_spec raw (Nat.ne_of_gt modulusPositive))
    have remBound : rem.val ≤ field.P.val := by
      rw [modVal]
      exact Nat.le_of_lt (Nat.mod_lt _ modulusPositive)
    obtain ⟨total, subRun, totalVal, _⟩ := spec_success (U64.sub_spec remBound)
    have rawNat : raw.val = (-v.val).toNat := by omega
    have remWord : UInt64.ofBitVec rem.bv = UInt64.ofNat (-v.val).toNat % P64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofBitVec, UInt64.toNat_mod, ← word_of_val raw _ rawNat, UInt64.toNat_ofBitVec,
        ← modulusValue]
      exact modVal
    have negation : (-.wide) = ok magnitude := negated
    rw [ite_eq_right sign, ite_eq_right pos, castWide, bind_ok, negation, bind_ok, castRaw, bind_ok,
      modRun, bind_ok, subRun, bind_ok, fp_new, residueSub rem total remBound totalVal, remWord]

theorem signed_index_difference (i j : Std.Usize)
    (hi : (i.val : Int) ≤ IScalar.max .I64) (hj : (j.val : Int) ≤ IScalar.max .I64) :
    ∃ delta, UScalar.hcast .I64 i - UScalar.hcast .I64 j = ok delta ∧
      delta.val = (i.val : Int) - (j.val : Int) := by
  have ci := UScalar.hcast_inBounds_spec .I64 i hi
  have cj := UScalar.hcast_inBounds_spec .I64 j hj
  simp only [lift, WP.spec_ok] at ci cj
  obtain ⟨delta, run, value⟩ := spec_success (I64.sub_spec (x := UScalar.hcast .I64 i)
    (y := UScalar.hcast .I64 j) (by scalar_tac) (by scalar_tac))
  exact ⟨delta, run, by rwa [ci, cj] at value⟩

end SlotVerify

#print axioms SlotVerify.fp_from_i64
#print axioms SlotVerify.signed_index_difference
