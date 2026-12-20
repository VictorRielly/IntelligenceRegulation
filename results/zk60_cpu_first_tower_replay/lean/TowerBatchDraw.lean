import SlotVerifyChallenge
import SlotVerifyField
import ZK60Formal.B6bTowerExec

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000

namespace TowerBatch

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2)
open ZK60.B6b.TowerExec (drawField drawStep)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord fromWord toWord_fromWord)

abbrev NativeDraw := Usize × field.Fp2 × field.Fp2
abbrev Draw := Nat × Fp2 × Fp2

def modelGen (item : first_batch.GeneratorTarget) : Draw :=
  (item.position.val, toWord item.source, toWord item.mask)

def modelDraw (item : NativeDraw) : Draw :=
  (item.1.val, toWord item.2.1, toWord item.2.2)

def fieldView (r : core.result.Result field.Fp2 first_batch.Refusal) (tr : Transcript) :
    Option (Fp2 × Tr) :=
  match r with
  | .Ok w => some (toWord w, modelTr tr)
  | .Err _ => none

theorem draw_field_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript) (allowZero : Bool)
    (room : t.counter.val < U64.max) :
    ∃ result ending, first_batch.draw_field step hash t allowZero = ok (result, ending) ∧
      ending.counter.val = t.counter.val + 1 ∧
      fieldView result ending = drawField H (modelTr t) allowZero := by
  let drawn := (modelTr t).challengeFp2 H
  let ending := nativeTr drawn.2
  have ran : Transcript.challenge_fp2 step t hash = ok (fromWord drawn.1, ending) :=
    SlotVerify.challenge_refines step hash H agrees t room
  have count : ending.counter.val = t.counter.val + 1 := by
    change (t.counter.val + 1) % 2 ^ 64 = t.counter.val + 1
    rw [Nat.mod_eq_of_lt]
    scalar_tac
  have zero : field.Fp2.is_zero (fromWord drawn.1) = ok drawn.1.isZero := by
    simpa only [toWord_fromWord] using SlotVerify.is_zero_run (fromWord drawn.1)
  have drawEq : drawn = (modelTr t).challengeFp2 H := rfl
  have view : modelTr ending = drawn.2 := SlotVerify.modelTr_nativeTr _
  cases useZero : allowZero
  · cases isZero : drawn.1.isZero
    · exact ⟨.Ok (fromWord drawn.1), ending,
        by simp [first_batch.draw_field, ran, zero, isZero], count,
        by simp [drawField, fieldView, ← drawEq, isZero, view, toWord_fromWord]⟩
    · exact ⟨.Err .DegenerateChallenge, ending,
        by simp [first_batch.draw_field, ran, zero, isZero], count,
        by simp [drawField, fieldView, ← drawEq, isZero]⟩
  · exact ⟨.Ok (fromWord drawn.1), ending,
      by simp [first_batch.draw_field, ran], count,
      by simp [drawField, fieldView, ← drawEq, view, toWord_fromWord]⟩

def modelSampleStep (H : HIn → Dig) (t : Tr) (item : Draw) (target : Fp2) (allowZero : Bool) :
    Option (Draw × Fp2 × Tr) := do
  let (a, t) ← drawField H t allowZero
  let (u, t) ← drawField H t allowZero
  pure ((item.1, a, u), (target.add (a.mul item.2.1)).add (u.mul item.2.2), t)

def sampleView (r : core.result.Result (NativeDraw × field.Fp2) first_batch.Refusal)
    (tr : Transcript) : Option (Draw × Fp2 × Tr) :=
  match r with
  | .Ok (p, dest) => some (modelDraw p, toWord dest, modelTr tr)
  | .Err _ => none

theorem draw_sample_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (start : Transcript)
    (item : first_batch.GeneratorTarget) (target : field.Fp2) (allowZero : Bool)
    (room : start.counter.val + 2 ≤ U64.max) :
    ∃ result ending, first_batch.draw_sample step hash start item target allowZero = ok (result, ending) ∧
      ending.counter.val ≤ start.counter.val + 2 ∧
      sampleView result ending = modelSampleStep H (modelTr start) (modelGen item) (toWord target) allowZero := by
  obtain ⟨real, afterR, realRun, countR, rView⟩ :=
    draw_field_refines step hash H agrees start allowZero (by omega)
  cases real with
  | Err error =>
    have refuse : drawField H (modelTr start) allowZero = none := rView.symm
    exact ⟨.Err error, afterR, by
      simp [first_batch.draw_sample, realRun, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], by omega,
      by simp [sampleView, modelSampleStep, refuse]⟩
  | Ok a =>
    have acceptR : drawField H (modelTr start) allowZero = some (toWord a, modelTr afterR) := rView.symm
    obtain ⟨mask, afterM, maskRun, countM, mView⟩ :=
      draw_field_refines step hash H agrees afterR allowZero (by omega)
    cases mask with
    | Err error =>
      have refuse : drawField H (modelTr afterR) allowZero = none := mView.symm
      exact ⟨.Err error, afterM, by
        simp [first_batch.draw_sample, realRun, maskRun, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], by omega,
        by simp [sampleView, modelSampleStep, acceptR, refuse]⟩
    | Ok u =>
      have acceptM : drawField H (modelTr afterR) allowZero = some (toWord u, modelTr afterM) := mView.symm
      let limit := ((toWord target).add ((toWord a).mul (toWord item.source))).add
        ((toWord u).mul (toWord item.mask))
      refine ⟨.Ok ((item.position, a, u), fromWord limit), afterM, ?_, by omega, ?_⟩
      · simp [first_batch.draw_sample, realRun, maskRun, limit, core.result.Result.Insts.CoreOpsTry.branch]
      · simp [sampleView, modelSampleStep, acceptR, acceptM, limit, modelDraw, modelGen, toWord_fromWord]

theorem draw_step_pair (H : HIn → Dig) (allowZero : Bool) (t : Tr) (target : Fp2)
    (old : List Draw) (item : Draw) :
    drawStep H allowZero (some (target, old, t)) item =
      (modelSampleStep H t item target allowZero).map fun (p, dest, tr) => (dest, old ++ [p], tr) := by
  cases r : drawField H t allowZero with
  | none => simp [drawStep, modelSampleStep, r]
  | some pair =>
    obtain ⟨a, next⟩ := pair
    cases m : drawField H next allowZero with
    | none => simp [drawStep, modelSampleStep, r, m]
    | some pair =>
      obtain ⟨u, ending⟩ := pair
      simp [drawStep, modelSampleStep, r, m]

#print axioms draw_field_refines
#print axioms draw_sample_refines
#print axioms draw_step_pair

end TowerBatch
