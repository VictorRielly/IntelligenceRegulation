import TowerFoldRound
import TowerFoldTranscript

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (FirstGeo canon firstStartT)
open D102.TranscriptBridge (toExecBytes toExecDig_toList)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord fromWord toWord_fromWord)

private def shapeLabel : Array U8 21#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8, 101#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 115#u8, 104#u8, 97#u8, 112#u8, 101#u8]

private def aRootLabel : Array U8 17#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8, 101#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 97#u8]

private def hRootLabel : Array U8 17#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8, 101#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 104#u8]

private def maskRootLabel : Array U8 20#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8, 101#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8]

private def targetLabel : Array U8 22#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8, 101#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 116#u8, 97#u8, 114#u8, 103#u8, 101#u8, 116#u8]

private def maskSumLabel : Array U8 24#usize := Array.make _ [
  98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8, 101#u8, 45#u8,
  102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8, 45#u8, 115#u8,
  117#u8, 109#u8]

private theorem absorb_root {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tr : Transcript)
    (label : Slice U8) (root : Array U8 32#usize)
    (fits : 32 + 8 + label.length + 8 + 32 ≤ Usize.max) :
    Transcript.absorb step tr hash label root.to_slice =
      ok (nativeTr ((modelTr tr).absorb H (toExecBytes label.val) (toExecDig root).toList)) := by
  simpa only [Array.val_to_slice, toExecDig_toList] using
    SlotVerify.absorb_refines step hash H agrees tr label root.to_slice (by simpa using fits)

private theorem absorb_one {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tr : Transcript)
    (label : Slice U8) (word : field.Fp2)
    (fits : 32 + 8 + label.length + 8 + 16 ≤ Usize.max) :
    Transcript.absorb_fp2 step tr hash label (Array.make 1#usize [word]).to_slice =
      ok (nativeTr ((modelTr tr).absorbFp2 H (toExecBytes label.val) [toWord word])) := by
  simpa [Array.val_to_slice, Array.make] using
    SlotVerify.absorb_fp2_refines step hash H agrees tr label (Array.make 1#usize [word]).to_slice
      (by simpa using fits)

def startView (r : core.result.Result (field.Fp2 × field.Fp2) first_fold.Refusal)
    (tr : Transcript) : Option (Fp2 × Fp2 × Tr) :=
  match r with
  | .Ok (eps, target) => some (toWord eps, toWord target, modelTr tr)
  | .Err _ => none

theorem start_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tr : Transcript)
    (G : FirstGeo) (batch : first_fold.SourceBatch) (pad samples : Usize)
    (aRoot hRoot : Array U8 32#usize) (maskSum : field.Fp2)
    (aRows : batch.a_rows.val = G.a.rows) (hRows : batch.h_rows.val = G.h.rows)
    (width : batch.width.val = G.a.width) (padSize : pad.val = G.a.pads)
    (sampleSize : samples.val = G.a.checks) (room : tr.counter.val < U64.max) :
    ∃ result ending,
      first_fold.start step hash tr batch pad samples aRoot hRoot maskSum = ok (result, ending) ∧
      ending.counter.val ≤ tr.counter.val + 1 ∧
      startView result ending = firstStart H G (modelTr tr) (toExecDig aRoot) (toExecDig hRoot)
        batch.allow_zero (toWord batch.target) (toWord maskSum) := by
  by_cases noSamples : samples = 0#usize
  · have zero : G.a.checks = 0 := by simpa [noSamples] using sampleSize.symm
    exact ⟨.Err .PadBudget, tr, by simp [first_fold.start, noSamples], by omega,
      by simp [firstStart, startView, zero]⟩
  by_cases fewPads : samples > pad
  · have fail : ¬ G.a.checks ≤ G.a.pads := by
      change pad.val < samples.val at fewPads
      omega
    exact ⟨.Err .PadBudget, tr, by simp [first_fold.start, noSamples, fewPads], by omega,
      by simp [firstStart, startView, fail]⟩
  by_cases pastWidth : pad > batch.width
  · have fail : ¬ G.a.pads ≤ G.a.width := by
      change batch.width.val < pad.val at pastWidth
      omega
    exact ⟨.Err .PadBudget, tr, by simp [first_fold.start, noSamples, fewPads, pastWidth], by omega,
      by simp [firstStart, startView, fail]⟩
  have pos : 0 < G.a.checks := by
    have positive : 0 < samples.val := by scalar_tac
    omega
  have fitPads : G.a.checks ≤ G.a.pads := by
    change ¬ pad.val < samples.val at fewPads
    omega
  have fitWidth : G.a.pads ≤ G.a.width := by
    change ¬ batch.width.val < pad.val at pastWidth
    omega
  cases maskOk : canon (toWord maskSum)
  · exact ⟨.Err .NonCanonical, tr,
      by simp [first_fold.start, noSamples, fewPads, pastWidth, native_canonical, maskOk], by omega,
      by simp [firstStart, startView, pos, fitPads, fitWidth, maskOk]⟩
  obtain ⟨shape, shapeRan, shapeSize, shapeView⟩ :=
    five_words_refines batch.a_rows batch.h_rows batch.width pad samples
  have exactShape : (alloc.vec.Vec.deref shape).length = 40 := by
    simpa [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length] using shapeSize
  have shapeBytes : toExecBytes shapeLabel.val = ascii "b6b-source-fold-shape" := by decide +kernel
  have aBytes : toExecBytes aRootLabel.val = ascii "b6b-source-fold-a" := by decide +kernel
  have hBytes : toExecBytes hRootLabel.val = ascii "b6b-source-fold-h" := by decide +kernel
  have mBytes : toExecBytes maskRootLabel.val = ascii "b6b-source-fold-mask" := by decide +kernel
  have tBytes : toExecBytes targetLabel.val = ascii "b6b-source-fold-target" := by decide +kernel
  have sBytes : toExecBytes maskSumLabel.val = ascii "b6b-source-fold-mask-sum" := by decide +kernel
  let shaped := (modelTr tr).absorb H (ascii "b6b-source-fold-shape") (toExecBytes shape.val)
  let rootedA := shaped.absorb H (ascii "b6b-source-fold-a") (toExecDig aRoot).toList
  let rootedH := rootedA.absorb H (ascii "b6b-source-fold-h") (toExecDig hRoot).toList
  let rootedMask := rootedH.absorb H (ascii "b6b-source-fold-mask") (toExecDig hRoot).toList
  let targeted := rootedMask.absorbFp2 H (ascii "b6b-source-fold-target") [toWord batch.target]
  let ready := targeted.absorbFp2 H (ascii "b6b-source-fold-mask-sum") [toWord maskSum]
  have shapeAbsorb : Transcript.absorb step tr hash shapeLabel.to_slice (alloc.vec.Vec.deref shape) =
      ok (nativeTr shaped) := by
    simpa only [shaped, Array.val_to_slice, shapeBytes, alloc.vec.Vec.deref, Slice.from_val] using
      SlotVerify.absorb_refines step hash H agrees tr shapeLabel.to_slice (alloc.vec.Vec.deref shape)
        (by rw [exactShape]; simp; scalar_tac)
  have aAbsorb : Transcript.absorb step (nativeTr shaped) hash aRootLabel.to_slice aRoot.to_slice =
      ok (nativeTr rootedA) := by
    simpa only [rootedA, Array.val_to_slice, aBytes, SlotVerify.modelTr_nativeTr] using
      absorb_root step hash H agrees (nativeTr shaped) aRootLabel.to_slice aRoot (by simp; scalar_tac)
  have hAbsorb : Transcript.absorb step (nativeTr rootedA) hash hRootLabel.to_slice hRoot.to_slice =
      ok (nativeTr rootedH) := by
    simpa only [rootedH, Array.val_to_slice, hBytes, SlotVerify.modelTr_nativeTr] using
      absorb_root step hash H agrees (nativeTr rootedA) hRootLabel.to_slice hRoot (by simp; scalar_tac)
  have mAbsorb : Transcript.absorb step (nativeTr rootedH) hash maskRootLabel.to_slice hRoot.to_slice =
      ok (nativeTr rootedMask) := by
    simpa only [rootedMask, Array.val_to_slice, mBytes, SlotVerify.modelTr_nativeTr] using
      absorb_root step hash H agrees (nativeTr rootedH) maskRootLabel.to_slice hRoot (by simp; scalar_tac)
  have tAbsorb : Transcript.absorb_fp2 step (nativeTr rootedMask) hash targetLabel.to_slice
      (Array.make 1#usize [batch.target]).to_slice = ok (nativeTr targeted) := by
    simpa only [targeted, Array.val_to_slice, tBytes, SlotVerify.modelTr_nativeTr] using
      absorb_one step hash H agrees (nativeTr rootedMask) targetLabel.to_slice batch.target (by simp; scalar_tac)
  have sAbsorb : Transcript.absorb_fp2 step (nativeTr targeted) hash maskSumLabel.to_slice
      (Array.make 1#usize [maskSum]).to_slice = ok (nativeTr ready) := by
    simpa only [ready, Array.val_to_slice, sBytes, SlotVerify.modelTr_nativeTr] using
      absorb_one step hash H agrees (nativeTr targeted) maskSumLabel.to_slice maskSum (by simp; scalar_tac)
  have readyView : ready = firstStartT H G (modelTr tr) (toExecDig aRoot) (toExecDig hRoot)
      (toWord batch.target) (toWord maskSum) := by
    simp only [ready, targeted, rootedMask, rootedH, rootedA, shaped, firstStartT,
      shapeView, aRows, hRows, width, padSize, sampleSize, List.append_assoc]
  let drawn := ready.challengeFp2 H
  let ending := nativeTr drawn.2
  have current : (nativeTr ready).counter.val = tr.counter.val := by
    change (nativeTr (modelTr tr)).counter.val = tr.counter.val
    rw [SlotVerify.nativeTr_modelTr]
  have squeeze : Transcript.challenge_fp2 step (nativeTr ready) hash = ok (fromWord drawn.1, ending) := by
    simpa only [drawn, ending, SlotVerify.modelTr_nativeTr] using
      SlotVerify.challenge_refines step hash H agrees (nativeTr ready) (by rwa [current])
  have after : ending.counter.val = tr.counter.val + 1 := by
    change (tr.counter.val + 1) % 2 ^ 64 = tr.counter.val + 1
    rw [Nat.mod_eq_of_lt]
    scalar_tac
  unfold shapeLabel at shapeAbsorb
  unfold aRootLabel at aAbsorb
  unfold hRootLabel at hAbsorb
  unfold maskRootLabel at mAbsorb
  unfold targetLabel at tAbsorb
  unfold maskSumLabel at sAbsorb
  have modelDraw : modelTr ending = drawn.2 := SlotVerify.modelTr_nativeTr _
  have drawEq : drawn = (firstStartT H G (modelTr tr) (toExecDig aRoot) (toExecDig hRoot)
      (toWord batch.target) (toWord maskSum)).challengeFp2 H := congrArg (Tr.challengeFp2 H) readyView
  cases canonicalDraw : canon drawn.1
  · refine ⟨.Err .NonCanonical, ending, ?_, by omega, ?_⟩
    · simp [first_fold.start, noSamples, fewPads, pastWidth, native_canonical, maskOk, lift, bind_ok, bind_tc_ok,
        shapeRan, shapeAbsorb, aAbsorb, hAbsorb, mAbsorb, tAbsorb, sAbsorb, squeeze, toWord_fromWord, canonicalDraw]
    · simp [startView, firstStart, pos, fitPads, fitWidth, maskOk, ← drawEq, canonicalDraw]
  by_cases degenerate : batch.allow_zero = false ∧ drawn.1.isZero = true
  · obtain ⟨disallowed, zero⟩ := degenerate
    refine ⟨.Err .DegenerateChallenge, ending, ?_, by omega, ?_⟩
    · simp [first_fold.start, noSamples, fewPads, pastWidth, native_canonical, maskOk,
        lift, bind_ok, shapeRan, shapeAbsorb, aAbsorb, hAbsorb, mAbsorb, tAbsorb, sAbsorb,
        squeeze, toWord_fromWord, canonicalDraw, disallowed, SlotVerify.is_zero_run, zero]
    · simp [startView, firstStart, pos, fitPads, fitWidth, maskOk, ← drawEq, canonicalDraw, disallowed, zero]
  · have allowed : batch.allow_zero = true ∨ drawn.1.isZero = false := by
      cases permit : batch.allow_zero <;> cases zero : drawn.1.isZero <;> simp_all
    let value := (toWord maskSum).add (drawn.1.mul (toWord batch.target))
    refine ⟨.Ok (fromWord drawn.1, fromWord value), ending, ?_, by omega, ?_⟩
    · rcases allowed with permit | nonzero
      · simp [first_fold.start, noSamples, fewPads, pastWidth, native_canonical, maskOk,
          lift, bind_ok, shapeRan, shapeAbsorb, aAbsorb, hAbsorb, mAbsorb, tAbsorb, sAbsorb,
          squeeze, toWord_fromWord, canonicalDraw, permit, value]
      · cases permit : batch.allow_zero <;>
          simp [first_fold.start, noSamples, fewPads, pastWidth, native_canonical, maskOk,
            lift, bind_ok, shapeRan, shapeAbsorb, aAbsorb, hAbsorb, mAbsorb, tAbsorb, sAbsorb,
            squeeze, toWord_fromWord, canonicalDraw, permit, SlotVerify.is_zero_run, nonzero, value]
    · simp [startView, firstStart, pos, fitPads, fitWidth, maskOk, ← drawEq, canonicalDraw, allowed,
        value, toWord_fromWord, modelDraw]

#print axioms start_refines

end TowerFold
