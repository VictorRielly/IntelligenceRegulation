import TowerFirstNative
import TowerDrawCounts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 145000
set_option maxRecDepth 128

namespace TowerFold

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Dig HIn MTag Fp2 Tr ascii)
open ZK60.B6b.TowerExec (Role WTerm Batch)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 oldColsR)
open SlotVerify (HashAgrees modelTr)
open SlotIrEval (toWord)
open alloc.vec (Vec)

/-- The installed first transition uses at most 628 draws of its fresh child transcript. -/
theorem first_child_counter {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (tags : Role → MTag)
    (key parent aRoot hRoot : Array U8 32#usize) (batch : batch_claims.ClaimBatch)
    (accepted : ClaimBind.batchShape batch = (128#usize, 1048576#usize, 7#usize, true))
    (proof : replay_first.DecodedFirst) (weighted : List WTerm) (out : Batch)
    (ran :
      (firstScalar H (blockFirstGeometry (toExecDig key) 21) (toExecDig key) (toExecDig parent)
        (toExecDig aRoot) (toExecDig hRoot) true (toWord batch.target) (viewFirstRung proof).fold).bind
        (replayAfterScalar lrV2 H tags (blockFirstGeometry (toExecDig key) 21) 21 true
          (toExecDig aRoot) (toExecDig hRoot) (viewFirstRung proof) weighted) = some out) :
    out.tr.counter.toNat ≤ 628 := by
  let G := blockFirstGeometry (toExecDig key) 21
  let p := viewFirstRung proof
  let scalar := firstScalar H G (toExecDig key) (toExecDig parent) (toExecDig aRoot) (toExecDig hRoot)
    true (toWord batch.target) p.fold
  obtain ⟨result, _, plan, counted⟩ := native_installed_plan step hash H agrees key parent aRoot hRoot
    proof.w2_root batch accepted proof.mask_sum proof.rounds.deref
  have model : planResult result = planModel H G p.w2Root scalar := by
    simpa only [G, p, scalar, viewFirstRung, Vec.deref, Slice.from_val] using plan
  change scalar.bind (replayAfterScalar lrV2 H tags G 21 true (toExecDig aRoot) (toExecDig hRoot) p weighted) =
    some out at ran
  rw [← replay_after_scalar_schedule, ← model] at ran
  cases result with
  | Err _ => simp [planResult] at ran
  | Ok raw =>
    obtain ⟨fold, positions, start⟩ := raw
    obtain ⟨_, checkedPositions⟩ := installed_plan_sizes H (toExecDig key) (toExecDig parent)
      (toExecDig aRoot) (toExecDig hRoot) batch proof fold positions start model
    have counter : (modelTr start).counter.toNat ≤ 77 := counted fold positions start rfl
    change fromPlanned H tags G 21 true (toExecDig aRoot) (toExecDig hRoot) p.cols weighted
      (toWord fold.epsilon, fold.point.val.map toWord, toWord fold.target, positions.val.map UScalar.val,
        modelTr start) = some out at ran
    simp only [fromPlanned, Option.bind_eq_bind] at ran
    obtain ⟨_, length, ready⟩ := Option.bind_eq_some_iff.mp ran
    have opensMatch : (positions.val.map UScalar.val).length = p.cols.length := by
      simpa [guard, List.length_map] using length
    obtain ⟨targets, read, bat⟩ := Option.bind_eq_some_iff.mp ready
    have rawCount := read_old_columns_length H tags G (toExecDig aRoot) (toExecDig hRoot)
      (fold.point.val.map toWord) (positions.val.map UScalar.val) p.cols targets opensMatch read
    have targetCount : targets.length = 275 := by simpa only [List.length_map, Vec.length, checkedPositions] using rawCount
    have countedBat := first_batch_count H 21 G.a G.w2 G.uWords (modelTr start) (ascii "b6b-w2-bat-weights")
      (toWord fold.epsilon) (toWord fold.target) (fold.point.val.map toWord) weighted targets true out bat
    omega

#print axioms first_child_counter

end TowerFold
