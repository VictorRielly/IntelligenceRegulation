import TowerFoldTranscript
import TowerFoldRound
import TowerBatchDraw

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 130000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (Role Shp Trans Batch LaterP canon drawField laterT0)
open D102.TranscriptBridge (toExecBytes toExecDig_toList)
open SlotIrEval (toWord)
open SlotVerify (HashAgrees modelTr nativeTr)
open private TowerFold.absorb_shape_refines from TowerFoldTranscript
private def sourceLabel : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8,
  101#u8]

private theorem sourceLabel_bytes : toExecBytes sourceLabel.val = ascii "b6b-later-fold-source" := by decide +kernel

private def destinationLabel : Array U8 26#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 100#u8, 101#u8, 115#u8, 116#u8, 105#u8,
  110#u8, 97#u8, 116#u8, 105#u8, 111#u8, 110#u8]

private theorem destinationLabel_bytes : toExecBytes destinationLabel.val = ascii "b6b-later-fold-destination" := by decide +kernel

private def rootLabel : Array U8 30#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 100#u8, 97#u8, 116#u8, 97#u8, 45#u8,
  97#u8, 110#u8, 100#u8, 45#u8, 117#u8, 45#u8, 114#u8, 111#u8, 111#u8, 116#u8]

private theorem rootLabel_bytes : toExecBytes rootLabel.val = ascii "b6b-later-fold-data-and-u-root" := by decide +kernel

private def targetLabel : Array U8 29#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 98#u8, 97#u8, 116#u8, 99#u8, 104#u8,
  101#u8, 100#u8, 45#u8, 116#u8, 97#u8, 114#u8, 103#u8, 101#u8, 116#u8]

private theorem targetLabel_bytes : toExecBytes targetLabel.val = ascii "b6b-later-fold-batched-target" := by decide +kernel

private def sumLabel : Array U8 20#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 108#u8, 97#u8, 116#u8, 101#u8, 114#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 117#u8, 45#u8, 115#u8, 117#u8, 109#u8]

private theorem sumLabel_bytes : toExecBytes sumLabel.val = ascii "b6b-later-fold-u-sum" := by decide +kernel

private def singletonWord (w : field.Fp2) : Array field.Fp2 1#usize := Array.make _ [w]

private theorem singletonWord_values (w : field.Fp2) : (singletonWord w).val = [w] := rfl

def laterStartView (result : core.result.Result field.Fp2 later_rung.Refusal)
    (ending : Transcript) : Option (Fp2 × Tr) :=
  match result with
  | .Ok eps => some (toWord eps, modelTr ending)
  | .Err _ => none

/-- The later-rung prefix absorbs both geometries and samples its first field word in model order. -/
theorem start_later_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (source next : first_fold.Shape) (srcRole nextRole : Role)
    (root : Array U8 32#usize) (target sum : field.Fp2) (allow : Bool)
    (room : t.counter.val < U64.max) :
    ∃ result ending, later_rung.start_later step hash t source next root target sum allow = ok (result, ending) ∧
      ending.counter.val ≤ t.counter.val + 1 ∧
      laterStartView result ending = (do
        guard (canon (toWord sum) = true)
        let geometry : Trans := ⟨TowerFold.modelShape srcRole source, TowerFold.modelShape nextRole next⟩
        let b : Batch := ⟨0, 0, [], toWord target, modelTr t, allow⟩
        let p : LaterP := ⟨toExecDig root, ⟨toWord sum, []⟩, []⟩
        drawField H (laterT0 H geometry (toExecDig root) b p) allow) := by
  let a := (modelTr t).absorb H (ascii "b6b-later-fold-source") (TowerFold.modelShape srcRole source).bytes
  let b := a.absorb H (ascii "b6b-later-fold-destination") (TowerFold.modelShape nextRole next).bytes
  let c := b.absorb H (ascii "b6b-later-fold-data-and-u-root") (toExecDig root).toList
  let d := c.absorbFp2 H (ascii "b6b-later-fold-batched-target") [toWord target]
  let e := d.absorbFp2 H (ascii "b6b-later-fold-u-sum") [toWord sum]
  have hA : first_fold.absorb_shape step hash t sourceLabel.to_slice source = ok (nativeTr a) := by
    simpa only [a, Array.val_to_slice, sourceLabel_bytes] using
      TowerFold.absorb_shape_refines step hash H agrees t sourceLabel.to_slice source srcRole (by simp; scalar_tac)
  have hB : first_fold.absorb_shape step hash (nativeTr a) destinationLabel.to_slice next = ok (nativeTr b) := by
    simpa only [b, Array.val_to_slice, destinationLabel_bytes, SlotVerify.modelTr_nativeTr] using
      TowerFold.absorb_shape_refines step hash H agrees (nativeTr a) destinationLabel.to_slice next nextRole
        (by simp; scalar_tac)
  have hC : Transcript.absorb step (nativeTr b) hash rootLabel.to_slice root.to_slice = ok (nativeTr c) := by
    simpa only [c, Array.val_to_slice, rootLabel_bytes, SlotVerify.modelTr_nativeTr, toExecDig_toList] using
      SlotVerify.absorb_refines step hash H agrees (nativeTr b) rootLabel.to_slice root.to_slice (by simp; scalar_tac)
  have hD : Transcript.absorb_fp2 step (nativeTr c) hash targetLabel.to_slice (singletonWord target).to_slice =
      ok (nativeTr d) := by
    simpa only [d, Array.val_to_slice, targetLabel_bytes, SlotVerify.modelTr_nativeTr, singletonWord_values, List.map_cons, List.map_nil] using
      SlotVerify.absorb_fp2_refines step hash H agrees (nativeTr c) targetLabel.to_slice
        (singletonWord target).to_slice (by simp; scalar_tac)
  have hE : Transcript.absorb_fp2 step (nativeTr d) hash sumLabel.to_slice (singletonWord sum).to_slice =
      ok (nativeTr e) := by
    simpa only [e, Array.val_to_slice, sumLabel_bytes, SlotVerify.modelTr_nativeTr, singletonWord_values, List.map_cons, List.map_nil] using
      SlotVerify.absorb_fp2_refines step hash H agrees (nativeTr d) sumLabel.to_slice
        (singletonWord sum).to_slice (by simp; scalar_tac)
  have count : (nativeTr e).counter.val = t.counter.val := by
    simp [e, d, c, b, a, Tr.absorbFp2, Tr.absorb, nativeTr, modelTr]
  have nativeCanon := TowerFold.native_canonical sum
  cases canonSum : canon (toWord sum) with
  | false =>
    refine ⟨.Err .Geometry, t, ?_, by omega, ?_⟩
    · simp only [later_rung.start_later, nativeCanon, canonSum, bind_tc_ok, bind_ok]
      rfl
    · simp [laterStartView, canonSum, guard]
  | true =>
    obtain ⟨drawn, ending, ran, draws, view⟩ :=
      TowerBatch.draw_field_refines step hash H agrees (nativeTr e) allow (by rwa [count])
    rw [count] at draws
    have started : (do
        guard (true = true)
        let geometry : Trans := ⟨TowerFold.modelShape srcRole source, TowerFold.modelShape nextRole next⟩
        let b : Batch := ⟨0, 0, [], toWord target, modelTr t, allow⟩
        let p : LaterP := ⟨toExecDig root, ⟨toWord sum, []⟩, []⟩
        drawField H (laterT0 H geometry (toExecDig root) b p) allow) =
        drawField H (modelTr (nativeTr e)) allow := by
      simp only [guard, if_true, pure_bind, SlotVerify.modelTr_nativeTr]
      rfl
    rw [started]
    let result : core.result.Result field.Fp2 later_rung.Refusal := match drawn with
      | .Ok eps => .Ok eps
      | .Err _ => .Err .Draw
    refine ⟨result, ending, ?_, by omega, ?_⟩
    · simp only [later_rung.start_later, nativeCanon, canonSum, bind_tc_ok, bind_ok, if_true, lift]
      change (do
        let t1 ← first_fold.absorb_shape step hash t sourceLabel.to_slice source
        let t2 ← first_fold.absorb_shape step hash t1 destinationLabel.to_slice next
        let t3 ← Transcript.absorb step t2 hash rootLabel.to_slice root.to_slice
        let t4 ← Transcript.absorb_fp2 step t3 hash targetLabel.to_slice (singletonWord target).to_slice
        let t5 ← Transcript.absorb_fp2 step t4 hash sumLabel.to_slice (singletonWord sum).to_slice
        let (d, after) ← first_batch.draw_field step hash t5 allow
        match d with
        | .Ok eps => ok (core.result.Result.Ok eps, after)
        | .Err _ => ok (core.result.Result.Err later_rung.Refusal.Draw, after)) = _
      simp only [hA, hB, hC, hD, hE, ran, bind_ok, bind_tc_ok]
      cases drawn <;> rfl
    · cases drawn <;> exact view

#print axioms start_later_refines

end TowerLater
