import TowerLaterPlan
import TowerLaterModelFacts
import TowerLaterFinish
import TowerBatchAdmissible

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii MTag)
open ZK60.B6b.TowerExec (Role Trans Batch laterT3 draws generatorWeights laterWeights)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 replayR laterColsR)
open SlotVerify (HashAgrees modelTr)
open SlotIrEval (toWord)
open CpuMerkleAuthenticate (RustDigest)
open TowerBatch (modelDraw drawsView)
open alloc.vec (Vec)
open private TowerLater.generatorsView from TowerLaterReadColumns
open private TowerLater.laterBatchModel from TowerLaterFinish

def transitionResult (r : core.result.Result first_bat.OutgoingBatch later_rung.Refusal) : Option Batch :=
  match r with
  | .Err _ => none
  | .Ok batch => some (readBatch batch)

def laterDraws (wire : later_rung.Transition) : Nat :=
  1 + wire.row_vars.val + (wire.source.checks.val + 3) / 4 + 1 + 2 * wire.source.checks.val

/-- One full serial later transition preserves the installed executable replay and the child counter bound. -/
theorem replay_later_refines {Backend Merkle : Type} (step : StepHash Backend) (hash : Backend)
    (impl : cpu_merkle_authenticate.MerkleHash Merkle) (merkle : Merkle)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (merkleAgrees : CpuMerkleAuthenticate.HashAgrees impl merkle H)
    (tags : Role → MTag) (T : Trans) (nttLog : Nat) (wire : later_rung.Transition)
    (shape : LaterShapeAgrees tags T nttLog wire)
    (root : RustDigest) (batch : first_bat.OutgoingBatch) (proof : later_rung.DecodedLater)
    (room : batch.tr.counter.val + laterDraws wire ≤ U64.max) :
    ∃ result, later_rung.replay_later step impl hash merkle wire root batch proof = ok result ∧
      transitionResult result = replayR lrV2 H tags nttLog T (toExecDig root) (readBatch batch) (readLaterProof proof) ∧
      ∀ outgoing, result = .Ok outgoing →
        outgoing.tr.counter.val ≤ batch.tr.counter.val + laterDraws wire ∧
        outgoing.weights.length = T.nxt.rows * T.nxt.width := by
  let p := readLaterProof proof
  let k := toExecDig root
  let b := readBatch batch
  have initialRoom : batch.tr.counter.val + 1 + wire.row_vars.val + (wire.source.checks.val + 3) / 4 ≤ U64.max := by
    unfold laterDraws at room
    omega
  obtain ⟨planResult, nativePlan, modelPlan, planCount⟩ := later_plan_refines step hash H agrees tags wire T nttLog
    shape root batch proof initialRoom
  have plannedReplay : replayR lrV2 H tags nttLog T k b p =
      (laterPlanResult planResult).bind (laterAfterSchedule H tags nttLog T k p.cols batch.allow_zero) := by
    rw [later_replay_split, ← modelPlan]
    rfl
  cases planResult with
  | Err reason =>
    refine ⟨.Err reason, ?_, ?_, ?_⟩
    · simp [later_rung.replay_later, nativePlan, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp only [k, b, p] at plannedReplay
      simp [plannedReplay, laterPlanResult, transitionResult]
    · intro _ rejected
      cases rejected
  | Ok plan =>
    have availableRows : T.src.rows ≤ 2 ^ T.src.rowVars := by
      obtain ⟨rows, _, _, _, _, _, _⟩ := later_shape_fields tags T nttLog wire shape
      simpa only [rows, shape.rowVars] using shape.sourceRows
    obtain ⟨pointSize, coeffSize, positionsSize⟩ := later_schedule_sizes H T k b p availableRows
      _ _ _ _ _ _ modelPlan.symm
    have points : plan.point.deref.length = wire.row_vars.val := by
      simpa only [List.length_map, Vec.deref, Slice.from_val, Slice.length, shape.rowVars] using pointSize
    have coeff : plan.folded.deref.length = T.src.width := by
      simpa only [List.length_map, Vec.deref, Slice.from_val, Slice.length] using coeffSize
    have bits : plan.point.deref.length ≤ Usize.numBits := by rw [points]; exact shape.rowBits.le
    have readModel := checked_later_columns_refines impl merkle H merkleAgrees tags T wire nttLog shape root
      plan.point.deref bits plan.positions.deref proof.columns.deref
    let old := later_rung.read_columns impl merkle wire root plan.point.deref plan.positions.deref proof.columns.deref
    cases oldRun : old using Result.cases with
    | div => simp [old, oldRun] at readModel
    | vis e cont => simp [old, oldRun] at readModel
    | ret outcome =>
      have readRun : later_rung.read_columns impl merkle wire root plan.point.deref plan.positions.deref
          proof.columns.deref = ok outcome := oldRun
      rw [readRun, bind_ok] at readModel
      have synchronized := Result.ok_injective readModel
      let oldModel : Option (List (Nat × Fp2 × Fp2)) := do
        guard ((plan.positions.val.map UScalar.val).length = p.cols.length)
        laterColsR lrV2 H tags T k (plan.point.val.map toWord) (plan.positions.val.map UScalar.val) p.cols
      have oldExact : TowerLater.generatorsView outcome = oldModel := by
        by_cases length : plan.positions.val.length = proof.columns.val.length <;>
          simpa [oldModel, p, k, readLaterProof, Vec.deref, Slice.from_val, List.length_map, guard, length]
            using synchronized
      have modelAfterRead : replayR lrV2 H tags nttLog T k b p = (oldModel.bind fun gens =>
          (draws H (laterT3 H (modelTr plan.tr) (toWord plan.target) gens) (ascii "b6b-later-bat-weights")
            (toWord plan.target) gens batch.allow_zero).bind (fun (scalar, target, samples, t) =>
            TowerLater.laterBatchModel T nttLog (plan.point.val.map toWord) (plan.folded.val.map toWord)
              (toWord plan.epsilon) scalar target samples t batch.allow_zero)) := by
        rw [plannedReplay]
        simp only [laterPlanResult, laterAfterSchedule, oldModel, TowerLater.laterBatchModel, Option.bind_eq_bind,
          Option.bind_assoc]
        rfl
      cases outcome with
      | Err reason =>
        refine ⟨.Err reason, ?_, ?_, ?_⟩
        · simp [later_rung.replay_later, nativePlan, readRun, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · simp only [k, b, p] at modelAfterRead
          simp [modelAfterRead, ← oldExact, TowerLater.generatorsView, transitionResult]
        · intro _ rejected
          cases rejected
      | Ok generators =>
        have sameGen : TowerColumn.generatorView = TowerColumn.modelGenerator := by
          funext g
          simp only [TowerColumn.generatorView, TowerColumn.modelGenerator]
        have countMatches : plan.positions.val.length = proof.columns.val.length := by
          by_contra mismatch
          simp [TowerLater.generatorsView, oldModel, readLaterProof, p, List.length_map, mismatch, guard] at oldExact
        have verified : laterColsR lrV2 H tags T k (plan.point.val.map toWord)
            (plan.positions.val.map UScalar.val) p.cols =
              some (generators.val.map TowerColumn.modelGenerator) := by
          simpa [TowerLater.generatorsView, sameGen, oldModel, p, readLaterProof, List.length_map, guard, countMatches]
            using oldExact.symm
        obtain ⟨length, modelInside⟩ := later_columns_sizes H tags T k _ _ p.cols _
          (by simp [p, readLaterProof, List.length_map, countMatches]) verified
        obtain ⟨_, _, _, checks, _, _, _⟩ := later_shape_fields tags T nttLog wire shape
        have generatorCount : generators.deref.length = wire.source.checks.val := by
          rw [checks]
          exact (by simpa only [Vec.deref, Slice.from_val, Slice.length, List.length_map] using length.trans positionsSize)
        have earlyCount := planCount plan rfl
        have bindRoom : plan.tr.counter.val + 1 + 2 * generators.deref.length ≤ U64.max := by
          rw [generatorCount]
          unfold laterDraws at room
          omega
        obtain ⟨bound, goals, batchDraws, ending, boundRun, goalsRun, drawsRun, numDraws, drawModel⟩ :=
          bind_and_draw_refines step hash H agrees plan.tr plan.target generators.deref batch.allow_zero bindRoom
        let candidates := generators.val.map TowerColumn.modelGenerator
        let batDraw := draws H (laterT3 H (modelTr plan.tr) (toWord plan.target) candidates)
          (ascii "b6b-later-bat-weights") (toWord plan.target) candidates batch.allow_zero
        have drawn : drawsView batchDraws ending = batDraw := by
          simpa only [batDraw, candidates, Vec.deref, Slice.from_val] using drawModel
        have afterBinds : replayR lrV2 H tags nttLog T k b p = (batDraw.bind (fun (scalar, target, samples, t) =>
            TowerLater.laterBatchModel T nttLog (plan.point.val.map toWord) (plan.folded.val.map toWord)
              (toWord plan.epsilon) scalar target samples t batch.allow_zero)) := by
          rw [modelAfterRead, ← oldExact]
          simp only [TowerLater.generatorsView, sameGen, Option.bind_some, batDraw, candidates]
        cases batchDraws with
        | Err reason =>
          have noDraw : batDraw = none := drawn.symm
          refine ⟨.Err .Draw, ?_, ?_, ?_⟩
          · simp (config := { zetaHave := true }) [later_rung.replay_later, nativePlan, readRun,
              boundRun, goalsRun, core.result.Result.Insts.CoreOpsTry.branch]
            simp only [lift, bind_ok]
            change Std.bind (first_batch.draw_targets step hash bound laterBatLabel.to_slice
              plan.target goals.deref batch.allow_zero) _ = _
            rw [drawsRun, bind_ok]
            rfl
          · simp only [k, b, p] at afterBinds
            simp [afterBinds, noDraw, transitionResult]
          · intro _ rejected
            cases rejected
        | Ok draw =>
          let samples := draw.samples.deref.val.map modelDraw
          have exactDraw : batDraw = some (toWord draw.scalar, toWord draw.target, samples, modelTr ending) := by
            simpa only [drawsView, samples, Vec.deref, Slice.from_val] using drawn.symm
          have insideSamples : draw.samples.deref.val.all (TowerWeights.positionFits wire.auth.domain) = true := by
            have all := TowerBatch.drawn_positions_canonical H
              (laterT3 H (modelTr plan.tr) (toWord plan.target) candidates) (ascii "b6b-later-bat-weights")
              (toWord plan.target) candidates batch.allow_zero T.src.domain modelInside _ _ _ _ exactDraw
            rw [List.all_eq_true]
            intro raw present
            have good := (all (modelDraw raw) (List.mem_map_of_mem present)).1
            apply decide_eq_true
            simpa only [modelDraw, shape.auth.domain] using good
          obtain ⟨out, finishing, kept, weightsLength, rendered⟩ := finish_later_batch_refines tags T nttLog wire
            shape plan.point.deref plan.folded.deref points coeff plan.epsilon draw ending batch.allow_zero insideSamples
          refine ⟨.Ok out, ?_, ?_, ?_⟩
          · simp (config := { zetaHave := true }) [later_rung.replay_later, nativePlan, readRun,
              boundRun, goalsRun, core.result.Result.Insts.CoreOpsTry.branch]
            simp only [lift, bind_ok]
            change Std.bind (first_batch.draw_targets step hash bound laterBatLabel.to_slice
              plan.target goals.deref batch.allow_zero) _ = _
            rw [drawsRun, bind_ok]
            exact finishing
          · simp only [k, b, p] at afterBinds
            simp only [afterBinds, exactDraw, Option.bind_some, transitionResult, samples, Vec.deref, Slice.from_val]
            simpa only [Vec.deref, Slice.from_val] using rendered
          · intro outgoing accepted
            cases accepted
            refine ⟨?_, weightsLength⟩
            rw [kept, generatorCount] at *
            unfold laterDraws
            omega

#print axioms replay_later_refines

end TowerLater
