import TowerFirstGeometry
import TowerFirstBatFinish

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 260000
set_option maxRecDepth 128

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr MTag Fp2 ascii)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (FirstGeo Role WTerm Batch firstBatchW blockT3)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 oldColsR)
open SlotVerify (HashAgrees modelTr)
open SlotIrEval (toWord)
open alloc.vec (Vec)
open private TowerColumn.generatorsView from TowerOldLoop
open private TowerTerm.keyFits from TowerTermRun

private def firstResultView (r : core.result.Result first_bat.OutgoingBatch replay_first.Refusal) : Option Batch :=
  match r with
  | .Ok out => TowerBatch.outgoingView (.Ok out)
  | .Err _ => none

private def oldModel (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (proof : replay_first.DecodedFirst) (point : Slice field.Fp2) (indices : Vec Usize) :
    Option (List (Nat × Fp2 × Fp2)) := do
  let positions := indices.val.map UScalar.val
  let columns := (viewFirstRung proof).cols
  guard (positions.length = columns.length)
  oldColsR lrV2 H tags G aRoot hRoot (point.val.map toWord) positions columns

private theorem limbCount (point : Slice field.Fp2) (rounds : Usize)
    (hPoint : point.length = 7) (hRounds : rounds.val = 7) : point.len = rounds :=
  UScalar.eq_of_val_eq (hPoint.trans hRounds.symm)

/-- The native first transition preserves the installed plan, authentication, and outgoing batch. -/
theorem replay_first_refines {Backend Merkle : Type} {K : Type} [Field K] [Algebra GF K]
    (step : StepHash Backend) (hash : Backend) (impl : cpu_merkle_authenticate.MerkleHash Merkle)
    (merkle : Merkle) (H : HIn → Dig) (agrees : HashAgrees step hash H)
    (merkleAgrees : CpuMerkleAuthenticate.HashAgrees impl merkle H)
    (u : K) (sq : u ^ 2 = algebraMap GF K 7) (tags : Role → MTag)
    (key parent aRoot hRoot : Array U8 32#usize) (batch : batch_claims.ClaimBatch)
    (authentication : old_columns.FirstShapes)
    (auth : TowerColumn.FirstShapesAgree tags (blockFirstGeometry (toExecDig key) 21) authentication)
    (authRounds : authentication.rounds.val = 7)
    (accepted : ClaimBind.batchShape batch = (128#usize, 1048576#usize, 7#usize, true))
    (proof : replay_first.DecodedFirst) (weighted : List WTerm)
    (termShape : ∀ term ∈ batch.terms.val, TowerTerm.inputFits (blockFirstGeometry (toExecDig key) 21).a.width term)
    (weightedShape : ∀ term ∈ weighted,
      TowerTerm.keyFits (blockFirstGeometry (toExecDig key) 21).a.width (TowerTerm.weightedWord term).1)
    (weightedCanon : ∀ term ∈ weighted, TowerTerm.keyCanon (TowerTerm.weightedWord term).1)
    (ports : batch.terms.val.map ClaimBind.nativeTermValue = weighted.map ClaimBind.weightedTermValue) :
    (do
      let result ← replay_first.replay_first step impl hash merkle key installedFirstGeometry authentication
        installedBatGeometry batch parent aRoot hRoot proof
      ok (firstResultView result)) =
    ok ((firstScalar H (blockFirstGeometry (toExecDig key) 21) (toExecDig key) (toExecDig parent)
        (toExecDig aRoot) (toExecDig hRoot) true (toWord batch.target) (viewFirstRung proof).fold).bind
      (replayAfterScalar lrV2 H tags (blockFirstGeometry (toExecDig key) 21) 21 true
        (toExecDig aRoot) (toExecDig hRoot) (viewFirstRung proof) weighted)) := by
  let G := blockFirstGeometry (toExecDig key) 21
  let p := viewFirstRung proof
  let scalar := firstScalar H G (toExecDig key) (toExecDig parent) (toExecDig aRoot) (toExecDig hRoot)
    true (toWord batch.target) p.fold
  obtain ⟨result, planned, model, counted⟩ := native_installed_plan step hash H agrees key parent aRoot hRoot
    proof.w2_root batch accepted proof.mask_sum proof.rounds.deref
  have modelPlan : planResult result = planModel H G p.w2Root scalar := by
    simpa only [G, p, scalar, viewFirstRung, Vec.deref, Slice.from_val] using model
  have allow : batch.allow_zero = true := congrArg (fun p => p.2.2.2) accepted
  have nativePlan : first_positions.plan_old_columns step hash key installedFirstGeometry
      ⟨installedFirstGeometry.a.rows, installedFirstGeometry.h.rows, batch.width, batch.rounds,
        batch.target, batch.allow_zero⟩ parent aRoot hRoot proof.w2_root proof.mask_sum proof.rounds.deref =
      ok result := planned
  change _ = ok (scalar.bind
    (replayAfterScalar lrV2 H tags G 21 true (toExecDig aRoot) (toExecDig hRoot) p weighted))
  rw [← replay_after_scalar_schedule, ← modelPlan]
  simp only [replay_first.replay_first, nativePlan, bind_ok, bind_tc_ok]
  cases result with
  | Err _ =>
    change (do
      let r ← ok (core.result.Result.Err replay_first.Refusal.Position)
      ok (firstResultView r)) = ok (none : Option Batch)
    exact bind_tc_ok
      (core.result.Result.Err replay_first.Refusal.Position :
        core.result.Result first_bat.OutgoingBatch replay_first.Refusal) (fun r => ok (firstResultView r))
  | Ok data =>
    obtain ⟨fold, positions, ending⟩ := data
    have startCounter : ending.counter.val ≤ 77 := counted _ _ _ rfl
    obtain ⟨foldSize, positionsSize⟩ := installed_plan_sizes H (toExecDig key) (toExecDig parent)
      (toExecDig aRoot) (toExecDig hRoot) batch proof fold positions ending modelPlan
    let point := fold.point.deref
    have pointSize : point.length = 7 := by
      simpa only [point, Vec.deref, Slice.from_val, Slice.length, Vec.length] using foldSize
    have roundLen := limbCount point authentication.rounds pointSize authRounds
    have readModel :=
      read_checked_old_columns impl merkle H merkleAgrees tags G authentication auth aRoot hRoot point
        roundLen positions.deref proof.columns.deref
    have afterPlan : (planResult (.Ok (fold, positions, ending))).bind
        (fromPlanned H tags G 21 true (toExecDig aRoot) (toExecDig hRoot) p.cols weighted) =
        (oldModel H tags G (toExecDig aRoot) (toExecDig hRoot) proof point positions).bind (fun goals =>
          firstBatchW H 21 G.a G.uWords G.w2 (blockT3 H (modelTr ending) (toWord fold.target) goals)
            (ascii "b6b-w2-bat-weights") (toWord fold.epsilon) (toWord fold.target)
            (point.val.map toWord) weighted goals true) := by
      change fromPlanned H tags G 21 true (toExecDig aRoot) (toExecDig hRoot) p.cols weighted
        (toWord fold.epsilon, fold.point.val.map toWord, toWord fold.target, positions.val.map UScalar.val,
          modelTr ending) = _
      simp only [fromPlanned, oldModel, Option.bind_eq_bind, Option.bind_assoc, point, p, Vec.deref, Slice.from_val]
    rw [afterPlan]
    change (do
      let r ← replay_first.finish_planned step impl hash merkle authentication installedBatGeometry batch
        aRoot hRoot proof fold positions.deref ending
      ok (firstResultView r)) = _
    unfold replay_first.finish_planned
    dsimp (config := { zetaHave := true }) only
    cases readRun : old_columns.read_old_columns impl merkle authentication aRoot hRoot point positions.deref
      proof.columns.deref using Result.cases with
    | div => simp [readRun] at readModel
    | vis event cont => simp [readRun] at readModel
    | ret found =>
      have relation : TowerColumn.generatorsView found =
          oldModel H tags G (toExecDig aRoot) (toExecDig hRoot) proof point positions := by
        apply Result.ok_injective
        have calculated := readModel
        rw [readRun, bind_ok] at calculated
        by_cases length : positions.val.length = proof.columns.val.length
        all_goals
          simpa [oldModel, viewFirstRung, Vec.deref, Slice.from_val, List.length_map, guard, length] using calculated
      rw [← relation]
      cases found with
      | Err _ =>
        simp only [bind_ok, bind_tc_ok, TowerColumn.generatorsView, Option.bind_none, firstResultView]
      | Ok goals =>
        have sameGenerator : TowerColumn.generatorView = TowerColumn.modelGenerator := by
          funext g
          simp only [TowerColumn.generatorView, TowerColumn.modelGenerator]
        have lengthMatches : positions.val.length = proof.columns.val.length := by
          by_contra h
          simp [TowerColumn.generatorsView, oldModel, p, viewFirstRung, List.length_map, guard, h] at relation
        have checked : oldColsR lrV2 H tags G (toExecDig aRoot) (toExecDig hRoot) (point.val.map toWord)
            (positions.val.map UScalar.val) p.cols = some (goals.val.map TowerColumn.modelGenerator) := by
          simpa only [oldModel, p, viewFirstRung, List.length_map, lengthMatches, guard, if_true, pure_bind,
            TowerColumn.generatorsView, sameGenerator] using relation.symm
        have modelLength : (goals.val.map TowerColumn.modelGenerator).length = (positions.val.map UScalar.val).length :=
          read_old_columns_length H tags G (toExecDig aRoot) (toExecDig hRoot) _ _ _ _
            (by simpa only [p, viewFirstRung, List.length_map] using lengthMatches) checked
        have goalsLen : goals.deref.length = 275 := by
          simpa only [Vec.deref, Slice.from_val, Slice.length, List.length_map, positionsSize] using modelLength
        have room : ending.counter.val + 1 + 2 * goals.deref.length ≤ U64.max := by
          rw [goalsLen]
          scalar_tac
        have inside := old_columns_positions H tags G (toExecDig aRoot) (toExecDig hRoot) _ _ _ _ checked
        have bits : point.length ≤ Usize.numBits := by
          rw [pointSize, Usize.numBits, UScalarTy.Usize_numBits_eq]
          rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> decide +kernel
        have fits : 1 + 2 * point.length ≤ G.uWords := by
          rw [pointSize]
          change 1 + 2 * 7 ≤ 1 + 2 * ZK60.B6b.rowVars 76
          decide +kernel
        have insideSlice : ∀ g ∈ goals.deref.val.map TowerColumn.modelGenerator, g.1 < G.a.domain := by
          simpa only [Vec.deref, Slice.from_val] using inside
        have inputsFit : ∀ t ∈ batch.terms.deref.val, TowerTerm.inputFits G.a.width t := by
          simpa only [Vec.deref, Slice.from_val, G] using termShape
        have termPorts : batch.terms.deref.val.map ClaimBind.nativeTermValue =
            weighted.map ClaimBind.weightedTermValue := by
          simpa only [Vec.deref, Slice.from_val] using ports
        have bat := TowerBatch.finish_first_batch_refines step hash H agrees u sq ending installedBatGeometry
          G.a G.w2 G.uWords 21 (installed_bat_geometry_agrees (toExecDig key)) fold.epsilon fold.target
          point batch.terms.deref weighted goals.deref true room insideSlice inputsFit weightedShape weightedCanon termPorts
          bits fits
        simp only [bind_ok, bind_tc_ok, allow]
        dsimp only [point] at bat
        cases finished : first_bat.finish_first_batch step hash ending installedBatGeometry fold.epsilon
            fold.point.deref fold.target batch.terms.deref goals.deref true using Result.cases with
        | div => simp [finished] at bat
        | vis event cont => simp [finished] at bat
        | ret next =>
          rw [finished, bind_ok] at bat
          cases next <;>
            simpa only [bind_ok, bind_tc_ok, firstResultView, TowerBatch.outgoingView, TowerColumn.generatorsView,
              sameGenerator, Option.bind_eq_bind, Option.bind_some, Vec.deref, Slice.from_val, point] using bat

#print axioms replay_first_refines

end TowerFold
