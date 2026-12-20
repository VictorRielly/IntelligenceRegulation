import TowerFoldLoop
import TowerFoldStart
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBackend

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2)
open ZK60.B6b.TowerExec (FirstGeo FoldP firstT0)
open SlotVerify (HashAgrees modelTr nativeTr)
open SlotIrEval (toWord)

def scalarView (r : core.result.Result (first_fold.ScalarFold × Transcript) first_fold.Refusal) :
    Option (Fp2 × List Fp2 × Fp2 × Tr) :=
  match r with
  | .Ok (out, tr) => some (toWord out.epsilon, out.point.val.map toWord, toWord out.target, modelTr tr)
  | .Err _ => none

/-- The verifier-owned shapes and the carrier of the already checked source batch agree. -/
structure ScalarGeometryFits (g : first_fold.FirstGeometry) (batch : first_fold.SourceBatch) : Prop where
  aRows : g.a.rows = batch.a_rows
  hRows : g.h.rows = batch.h_rows
  width : g.a.width = batch.width
  rounds : g.rounds = batch.rounds
  modelRounds : g.rounds.val = (modelGeometry g).k
  maskWords : g.mask_words.val = (modelGeometry g).uWords
  pads : g.pad_words = g.a.pads
  samples : g.samples = g.a.checks
  room : g.rounds.val + 1 ≤ U64.max

theorem replay_scalar_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (key parent aRoot hRoot : Array U8 32#usize) (g : first_fold.FirstGeometry)
    (batch : first_fold.SourceBatch) (maskSum : field.Fp2) (rounds : Slice (field.Fp2 × field.Fp2))
    (geometry : ScalarGeometryFits g batch) :
    (do
      let native ← first_fold.replay_first_scalar step hash key g batch parent aRoot hRoot maskSum rounds
      ok (scalarView native)) =
    ok (firstScalar H (modelGeometry g) (toExecDig key) (toExecDig parent) (toExecDig aRoot) (toExecDig hRoot)
      batch.allow_zero (toWord batch.target) ⟨toWord maskSum, rounds.val.map modelRound⟩) := by
  let fresh := firstT0 H (toExecDig key) (modelGeometry g) (toExecDig parent)
  let t := nativeTr fresh
  have setup : first_fold.first_transcript step hash key g parent = ok t :=
    first_transcript_refines step hash H agrees key parent g geometry.maskWords
  have showed : modelTr t = fresh := SlotVerify.modelTr_nativeTr _
  have counter : t.counter.val = 0 := rfl
  have matchCount : batch.rounds.val = (modelGeometry g).k :=
    (congrArg UScalar.val geometry.rounds).symm.trans geometry.modelRounds
  by_cases count : rounds.len = batch.rounds
  · have length : rounds.val.length = (modelGeometry g).k := (congrArg UScalar.val count).trans matchCount
    have room : rounds.length + 1 ≤ U64.max := by
      change rounds.val.length + 1 ≤ U64.max
      rw [length, ← geometry.modelRounds]
      exact geometry.room
    obtain ⟨started, after, runStart, bound, startModel⟩ :=
      start_refines step hash H agrees t (modelGeometry g) batch g.pad_words g.samples aRoot hRoot maskSum
        (congrArg UScalar.val geometry.aRows.symm) (congrArg UScalar.val geometry.hRows.symm)
        (congrArg UScalar.val geometry.width.symm) (congrArg UScalar.val geometry.pads)
        (congrArg UScalar.val geometry.samples) (by rw [counter]; scalar_tac)
    cases started with
    | Err reason =>
      have none : firstStart H (modelGeometry g) fresh (toExecDig aRoot) (toExecDig hRoot)
          batch.allow_zero (toWord batch.target) (toWord maskSum) = none := by
        simpa only [showed, startView] using startModel.symm
      simp [first_fold.replay_first_scalar, geometry.aRows, geometry.hRows, geometry.width, geometry.rounds,
        setup, count, runStart, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        firstScalar, length, fresh, none, scalarView]
    | Ok vals =>
      obtain ⟨eps, target⟩ := vals
      have someStart : firstStart H (modelGeometry g) fresh (toExecDig aRoot) (toExecDig hRoot)
          batch.allow_zero (toWord batch.target) (toWord maskSum) =
            some (toWord eps, toWord target, modelTr after) := by
        simpa only [showed, startView] using startModel.symm
      obtain ⟨folded, ending, runLoop, _, loopModel⟩ :=
        replay_rounds_refines step hash H agrees after rounds target (by omega)
      cases folded with
      | Err reason =>
        have none : ZK60.B6b.TowerExec.foldRounds H (rounds.val.map modelRound) [] (toWord target)
            (modelTr after) [] = none := loopModel.symm
        simp [first_fold.replay_first_scalar, geometry.aRows, geometry.hRows, geometry.width, geometry.rounds,
          setup, count, runStart, runLoop, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          firstScalar, length, fresh, someStart, none, scalarView]
      | Ok vals =>
        obtain ⟨point, finalTarget⟩ := vals
        have done : ZK60.B6b.TowerExec.foldRounds H (rounds.val.map modelRound) [] (toWord target)
            (modelTr after) [] = some (point.val.map toWord, toWord finalTarget, modelTr ending, []) :=
          loopModel.symm
        simp [first_fold.replay_first_scalar, geometry.aRows, geometry.hRows, geometry.width, geometry.rounds,
          setup, count, runStart, runLoop, core.result.Result.Insts.CoreOpsTry.branch,
          firstScalar, length, fresh, someStart, done, scalarView]
  · have mismatch : rounds.val.length ≠ (modelGeometry g).k := fun eq =>
      count (UScalar.eq_of_val_eq (eq.trans matchCount.symm))
    simp [first_fold.replay_first_scalar, geometry.aRows, geometry.hRows, geometry.width, geometry.rounds,
      setup, count, firstScalar, mismatch, scalarView]

#print axioms replay_scalar_refines

end TowerFold
