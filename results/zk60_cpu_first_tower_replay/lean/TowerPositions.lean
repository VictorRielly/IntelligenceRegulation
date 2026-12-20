import TowerPositionBudget
import OpeningIndexLoop
import SourceChunk

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr ascii)
open ZK60.B6b.TowerExec (Shp)
open D102.TranscriptBridge (toExecBytes toExecDig_toList)
open SlotVerify (HashAgrees modelTr nativeTr spec_success)

private def w2BindLabel : Array U8 32#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 98#u8, 105#u8, 110#u8, 100#u8, 45#u8, 119#u8,
  50#u8, 45#u8, 98#u8, 101#u8, 102#u8, 111#u8, 114#u8, 101#u8, 45#u8, 111#u8,
  108#u8, 100#u8, 45#u8, 112#u8, 111#u8, 115#u8, 105#u8, 116#u8, 105#u8,
  111#u8, 110#u8, 115#u8]

/-- The selected old positions follow the W2 root bind and cost 69 child draws. -/
theorem installed_old_positions_of_scalar {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (key parent aRoot hRoot w2Root : Array U8 32#usize) (batch : first_fold.SourceBatch)
    (maskSum : field.Fp2) (rounds : Slice (field.Fp2 × field.Fp2)) (fold : first_fold.ScalarFold)
    (t : Transcript) (afterScalar : t.counter.val ≤ 8)
    (scalar : first_fold.replay_first_scalar step hash key installedFirstGeometry batch parent aRoot hRoot
      maskSum rounds = ok (.Ok (fold, t))) :
    ∃ out : alloc.vec.Vec Usize, ∃ indices ending,
      first_positions.plan_old_columns step hash key installedFirstGeometry batch parent aRoot hRoot
        w2Root maskSum rounds = ok (.Ok (fold, out, nativeTr ending)) ∧
      ((modelTr t).absorb H (ascii "b6b-bind-w2-before-old-positions") (toExecDig w2Root).toList).challengeIndices
        H 275 (2 ^ 21) = some (indices, ending) ∧
      out.val.map UScalar.val = indices ∧ indices.length = 275 ∧
      ending.counter.toNat = t.counter.val + 69 := by
  have width : (21#usize).val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide +kernel
  have platCast : (UScalar.cast .Usize core.num.Usize.BITS).val = System.Platform.numBits := by
    have bits : core.num.Usize.BITS.val = System.Platform.numBits := by
      rw [ClaimSource.usize_BITS_value, Usize.numBits, UScalarTy.Usize_numBits_eq]
    have size : UScalarTy.U32.numBits ≤ UScalarTy.Usize.numBits := by
      change 32 ≤ System.Platform.numBits
      rcases System.Platform.numBits_eq with n | n <;> rw [n] <;> decide +kernel
    exact (UScalar.cast_val_mod_pow_greater_numBits_eq .Usize core.num.Usize.BITS size).trans bits
  have geometry : ¬ UScalar.cast .Usize core.num.Usize.BITS ≤ installedFirstGeometry.a.code_log := by
    change ¬ (UScalar.cast .Usize core.num.Usize.BITS).val ≤ (21#usize).val
    rw [platCast]
    exact Nat.not_le.mpr width
  obtain ⟨domain, shifted, rawDomain, _⟩ :=
    spec_success (Usize.ShiftLeft_spec 1#usize 21#usize width)
  have domainValue : domain.val = 2 ^ 21 := by
    rw [rawDomain, Nat.shiftLeft_eq]
    change 2097152 % Usize.size = 2097152
    apply Nat.mod_eq_of_lt
    rw [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with n | n <;> rw [n] <;> decide +kernel
  let bound := (modelTr t).absorb H (ascii "b6b-bind-w2-before-old-positions") (toExecDig w2Root).toList
  have label : toExecBytes w2BindLabel.val = ascii "b6b-bind-w2-before-old-positions" := by decide +kernel
  have absorbed : Transcript.absorb step t hash w2BindLabel.to_slice w2Root.to_slice = ok (nativeTr bound) := by
    simpa only [bound, Array.val_to_slice, label, toExecDig_toList] using
      SlotVerify.absorb_refines step hash H agrees t w2BindLabel.to_slice w2Root.to_slice (by simp; scalar_tac)
  have boundCounter : (nativeTr bound).counter.val = t.counter.val := by
    simp [bound, Tr.absorb, nativeTr, modelTr]
  have power : ZK60.Exec.isPow2 domain.val = true := by rw [domainValue]; decide +kernel
  have room : (nativeTr bound).counter.val + ((275#usize).val + 3) / 4 ≤ U64.max := by
    rw [boundCounter]
    have needed : ((275#usize).val + 3) / 4 = 69 := by scalar_tac
    rw [needed]
    scalar_tac
  obtain ⟨out, indices, ending, model, native, values, size, counter⟩ :=
    SlotVerify.OpeningIndex.indices_refines step hash H agrees (nativeTr bound) 275#usize domain power room
  refine ⟨out, indices, ending, ?_, ?_, values, ?_, ?_⟩
  · simp only [first_positions.plan_old_columns, scalar, bind_ok, lift, geometry, ↓reduceIte]
    change (do
      let d ← (1#usize : Usize) <<< 21#usize
      let start ← Transcript.absorb step t hash w2BindLabel.to_slice w2Root.to_slice
      let r ← opening_indices.indices step start hash 275#usize d
      ok (core.result.Result.Ok (fold, r.1, r.2))) = _
    simp only [shifted, absorbed, bind_tc_ok]
    simp only [native, bind_tc_ok]
  · have count : (275#usize).val = 275 := by scalar_tac
    simpa only [bound, SlotVerify.modelTr_nativeTr, count, domainValue] using model
  · rw [← values, List.length_map]
    exact size
  · simpa only [boundCounter, show ((275#usize).val + 3) / 4 = 69 by scalar_tac] using counter

#print axioms installed_old_positions_of_scalar

end TowerFold
