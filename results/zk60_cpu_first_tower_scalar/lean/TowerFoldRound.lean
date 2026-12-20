import ClaimWeightStep
import SlotVerifyChallenge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii)
open ZK60.B6b.TowerExec (advance canon dbl)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord fromWord toWord_fromWord)
open D102.TranscriptBridge (toExecBytes)

private def roundLabel : Array U8 21#usize := Array.make _ [98#u8, 54#u8, 98#u8, 45#u8, 115#u8, 111#u8, 117#u8, 114#u8, 99#u8, 101#u8, 45#u8, 102#u8, 111#u8, 108#u8, 100#u8, 45#u8, 114#u8, 111#u8, 117#u8, 110#u8, 100#u8]

private theorem absorb_round {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tr : Transcript) (c q : field.Fp2) :
    Transcript.absorb_fp2 step tr hash roundLabel.to_slice (Array.make 2#usize [c, q]).to_slice =
      ok (nativeTr ((modelTr tr).absorbFp2 H (ascii "b6b-source-fold-round") [toWord c, toWord q])) := by
  have labelBytes : toExecBytes roundLabel.val = ascii "b6b-source-fold-round" := by decide +kernel
  have fits : 32 + 8 + roundLabel.to_slice.length + 8 +
      16 * (Array.make 2#usize [c, q]).to_slice.length ≤ Usize.max := by simp; scalar_tac
  simpa [labelBytes, Array.val_to_slice, Array.make] using
    SlotVerify.absorb_fp2_refines step hash H agrees tr roundLabel.to_slice
      (Array.make 2#usize [c, q]).to_slice fits

theorem native_canonical (v : field.Fp2) :
    first_fold.canonical v = ok (canon (toWord v)) := by
  exact ClaimBind.native_canon v

private theorem eval_next (c q x target : field.Fp2) :
    (do
      let twice ← field.Fp2.double c
      let delta ← field.Fp2.sub target twice
      let lin ← field.Fp2.sub delta q
      let w ← field.Fp2.mul x q
      let s ← field.Fp2.add lin w
      let z ← field.Fp2.mul x s
      field.Fp2.add c z) =
    ok (fromWord ((toWord c).add ((toWord x).mul
      ((((toWord target).sub (dbl (toWord c))).sub (toWord q)).add ((toWord x).mul (toWord q)))))) := by
  simp only [field.Fp2.double, SlotIrEval.add_run, SlotIrEval.mul_run, SlotVerify.sub_run,
    bind_ok, toWord_fromWord, dbl]

def roundView (r : core.result.Result (field.Fp2 × field.Fp2) first_fold.Refusal)
    (tr : Transcript) : Option (Fp2 × Fp2 × Tr) :=
  match r with
  | .Ok (x, v) => some (toWord x, toWord v, modelTr tr)
  | .Err _ => none

theorem advance_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tr : Transcript)
    (c q target : field.Fp2) (room : tr.counter.val < U64.max) :
    ∃ result ending,
      first_fold.advance step hash tr c q target = ok (result, ending) ∧
      ending.counter.val ≤ tr.counter.val + 1 ∧
      roundView result ending = advance H (toWord c, toWord q) (toWord target) (modelTr tr) := by
  cases validC : canon (toWord c)
  · refine ⟨.Err .NonCanonical, tr, ?_, by omega, ?_⟩
    · simp [first_fold.advance, native_canonical, validC]
    · simp [roundView, advance, validC]
  cases validQ : canon (toWord q)
  · refine ⟨.Err .NonCanonical, tr, ?_, by omega, ?_⟩
    · simp [first_fold.advance, native_canonical, validC, validQ]
    · simp [roundView, advance, validC, validQ]
  let fed := (modelTr tr).absorbFp2 H (ascii "b6b-source-fold-round") [toWord c, toWord q]
  let draw := fed.challengeFp2 H
  let sent := nativeTr fed
  let ending := nativeTr draw.2
  have sameCounter : sent.counter.val = tr.counter.val := by
    change (nativeTr (modelTr tr)).counter.val = tr.counter.val
    rw [SlotVerify.nativeTr_modelTr]
  have squeeze : Transcript.challenge_fp2 step sent hash = ok (fromWord draw.1, ending) := by
    simpa only [sent, ending, draw, SlotVerify.modelTr_nativeTr] using
      SlotVerify.challenge_refines step hash H agrees sent (by rwa [sameCounter])
  have counter : ending.counter.val = tr.counter.val + 1 := by
    change (tr.counter.val + 1) % 2 ^ 64 = tr.counter.val + 1
    rw [Nat.mod_eq_of_lt]
    scalar_tac
  have roundBytes := absorb_round step hash H agrees tr c q
  change _ = ok sent at roundBytes
  unfold roundLabel at roundBytes
  have view : modelTr ending = draw.2 := SlotVerify.modelTr_nativeTr _
  cases validX : canon draw.1
  · refine ⟨.Err .NonCanonical, ending, ?_, by omega, ?_⟩
    · simp [first_fold.advance, native_canonical, validC, validQ, lift, bind_ok, roundBytes, squeeze,
        toWord_fromWord, validX]
    · simp [roundView, advance, validC, validQ, ← show draw = ((modelTr tr).absorbFp2 H (ascii "b6b-source-fold-round") [toWord c, toWord q]).challengeFp2 H from rfl, validX]
  · let target' := (toWord c).add (draw.1.mul
        ((((toWord target).sub (dbl (toWord c))).sub (toWord q)).add (draw.1.mul (toWord q))))
    refine ⟨.Ok (fromWord draw.1, fromWord target'), ending, ?_, by omega, ?_⟩
    · simp [first_fold.advance, native_canonical, validC, validQ, lift, bind_ok, roundBytes, squeeze, toWord_fromWord,
        validX, field.Fp2.double, SlotIrEval.add_run, SlotIrEval.mul_run, SlotVerify.sub_run, target', dbl]
    · simp [roundView, advance, validC, validQ, ← show draw = ((modelTr tr).absorbFp2 H (ascii "b6b-source-fold-round") [toWord c, toWord q]).challengeFp2 H from rfl, validX, target', view,
        toWord_fromWord]

#print axioms advance_refines

end TowerFold
