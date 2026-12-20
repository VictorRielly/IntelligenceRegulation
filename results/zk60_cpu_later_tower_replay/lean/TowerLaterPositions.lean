import TowerPositions
import ZK60Formal.Lib.SegmentRun.JHonest.TowerTotal
import TowerTermPrepare

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 135000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr ascii)
open D102.TranscriptBridge (toExecBytes toExecDig_toList)
open SlotVerify (HashAgrees modelTr nativeTr spec_success)
open ZK60.Lib.SegmentRun.JHonest.TowerTotal (isPow2_pow_two)

private def nextRootLabel : Array U8 40#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  98#u8, 105#u8, 110#u8, 100#u8, 45#u8, 110#u8, 101#u8, 120#u8, 116#u8, 45#u8,
  98#u8, 101#u8, 102#u8, 111#u8, 114#u8, 101#u8, 45#u8, 111#u8, 108#u8, 100#u8,
  45#u8, 112#u8, 111#u8, 115#u8, 105#u8, 116#u8, 105#u8, 111#u8, 110#u8, 115#u8] (by decide +kernel)


/-- The sampled columns follow the next root and consume exactly one squeeze for each four positions. -/
theorem later_positions_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (source : first_fold.Shape) (nextRoot : Array U8 32#usize)
    (bits : source.code_log.val < Usize.numBits)
    (room : t.counter.val + (source.checks.val + 3) / 4 ≤ U64.max) :
    ∃ (out : alloc.vec.Vec Usize) (positions : List Nat) (ending : Tr),
      later_rung.later_positions step hash t source nextRoot = ok (out, nativeTr ending) ∧
      ((modelTr t).absorb H (ascii "b6b-later-bind-next-before-old-positions") (toExecDig nextRoot).toList).challengeIndices
        H source.checks.val (2 ^ source.code_log.val) = some (positions, ending) ∧
      out.val.map UScalar.val = positions ∧ out.length = source.checks.val ∧
      ending.counter.toNat = t.counter.val + (source.checks.val + 3) / 4 := by
  have platform : source.code_log.val < System.Platform.numBits := by
    simpa only [Usize.numBits, UScalarTy.Usize_numBits_eq] using bits
  obtain ⟨domain, shifted, rawDomain, _⟩ :=
    spec_success (Usize.ShiftLeft_spec 1#usize source.code_log platform)
  have domainValue : domain.val = 2 ^ source.code_log.val := by
    rw [rawDomain, Nat.shiftLeft_eq]
    have one : (1#usize).val = 1 := by scalar_tac
    rw [one, Nat.one_mul, Nat.mod_eq_of_lt]
    rw [Usize.size]
    exact Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) bits
  let start := (modelTr t).absorb H (ascii "b6b-later-bind-next-before-old-positions") (toExecDig nextRoot).toList
  have label : toExecBytes nextRootLabel.val = ascii "b6b-later-bind-next-before-old-positions" := by decide +kernel
  have absorbed : Transcript.absorb step t hash nextRootLabel.to_slice nextRoot.to_slice = ok (nativeTr start) := by
    simpa only [start, Array.val_to_slice, label, toExecDig_toList] using
      SlotVerify.absorb_refines step hash H agrees t nextRootLabel.to_slice nextRoot.to_slice (by simp; scalar_tac)
  have count : (nativeTr start).counter.val = t.counter.val := by
    simp [start, Tr.absorb, nativeTr, modelTr]
  have power : ZK60.Exec.isPow2 domain.val = true := by
    rw [domainValue]
    exact isPow2_pow_two _
  obtain ⟨out, positions, ending, model, run, view, len, fuel⟩ :=
    SlotVerify.OpeningIndex.indices_refines step hash H agrees (nativeTr start) source.checks domain power
      (by rwa [count])
  refine ⟨out, positions, ending, ?_, ?_, view, len, ?_⟩
  · simp only [later_rung.later_positions, lift, bind_ok]
    change (do
      let t' ← Transcript.absorb step t hash nextRootLabel.to_slice nextRoot.to_slice
      let domain ← (1#usize : Usize) <<< source.code_log
      opening_indices.indices step t' hash source.checks domain) = _
    simp only [absorbed, shifted, run, bind_tc_ok]
  · simpa only [SlotVerify.modelTr_nativeTr, domainValue] using model
  · simpa only [count] using fuel

#print axioms later_positions_refines

end TowerLater
