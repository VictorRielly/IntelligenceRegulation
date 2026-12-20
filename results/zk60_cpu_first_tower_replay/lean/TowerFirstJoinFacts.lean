import TowerFirstSchedule
import ZK60Formal.Lib.SegmentRun.JHonest.TowerWire

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000

namespace TowerFold

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Dig HIn Tr MTag Fp2 ascii)
open ZK60.B6b.TowerExec (FirstGeo Shp Role OldCol)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 oldColsR)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (challengeIndices_length)
open SlotIrEval (toWord)

theorem planned_positions_length (H : HIn → Dig) (G : FirstGeo) (w2Root : Dig)
    (scalar : Option (Fp2 × List Fp2 × Fp2 × Tr)) (eps target : Fp2) (point : List Fp2)
    (positions : List Nat) (t : Tr)
    (plan : planModel H G w2Root scalar = some (eps, point, target, positions, t)) :
    positions.length = G.a.checks := by
  obtain ⟨prior, rfl⟩ := planned_retains_point H G w2Root scalar eps target point positions t plan
  let start := prior.absorb H (ascii "b6b-bind-w2-before-old-positions") w2Root.toList
  have read : (start.challengeIndices H G.a.checks G.a.domain).bind
      (fun x => some (eps, point, target, x.1, x.2)) = some (eps, point, target, positions, t) := plan
  obtain ⟨⟨drawn, ending⟩, draw, joined⟩ := Option.bind_eq_some_iff.mp read
  have accepted : (eps, point, target, drawn, ending) = (eps, point, target, positions, t) :=
    Option.some.inj joined
  have same : drawn = positions := congrArg (fun x : Fp2 × List Fp2 × Fp2 × List Nat × Tr => x.2.2.2.1) accepted
  rw [← same]
  exact challengeIndices_length H start G.a.checks G.a.codeLog drawn ending draw

private theorem length_mapM_success {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (ran : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    have empty : [] = ys := Option.some.inj ran
    rw [← empty]
    rfl
  | cons x rest ih =>
    rw [List.mapM_cons] at ran
    change (f x).bind (fun y => (rest.mapM f).bind (fun tail => some (y :: tail))) = some ys at ran
    obtain ⟨head, _, next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨tail, computed, joined⟩ := Option.bind_eq_some_iff.mp next
    rw [← Option.some.inj joined, List.length_cons, ih tail computed, List.length_cons]

theorem read_old_columns_length (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (point : List Fp2) (positions : List Nat) (columns : List OldCol)
    (targets : List (Nat × Fp2 × Fp2)) (sameLength : positions.length = columns.length)
    (checked : oldColsR lrV2 H tags G aRoot hRoot point positions columns = some targets) :
    targets.length = positions.length := by
  unfold oldColsR at checked
  rw [length_mapM_success _ _ _ checked, List.length_zip, sameLength, Nat.min_self]

/-- The successful installed plan has seven fold coordinates and exactly 275 ordered positions. -/
theorem installed_plan_sizes (H : HIn → Dig)
    (key parent aRoot hRoot : Dig) (batch : batch_claims.ClaimBatch) (proof : replay_first.DecodedFirst)
    (fold : first_fold.ScalarFold) (positions : alloc.vec.Vec Usize) (t : Transcript)
    (plan : planResult (.Ok (fold, positions, t)) =
      planModel H (blockFirstGeometry key 21) (viewFirstRung proof).w2Root
        (firstScalar H (blockFirstGeometry key 21) key parent aRoot hRoot true
          (toWord batch.target) (viewFirstRung proof).fold)) :
    fold.point.length = 7 ∧ positions.length = 275 := by
  let G := blockFirstGeometry key 21
  let p := viewFirstRung proof
  let scalar := firstScalar H G key parent aRoot hRoot true (toWord batch.target) p.fold
  have planned : planModel H G p.w2Root scalar = some
      (toWord fold.epsilon, fold.point.val.map toWord, toWord fold.target, positions.val.map UScalar.val,
        SlotVerify.modelTr t) := plan.symm
  obtain ⟨prior, calculated⟩ := planned_retains_point H G p.w2Root scalar _ _ _ _ _ planned
  have pointCount := first_scalar_point_count H G key parent aRoot hRoot true (toWord batch.target)
    p.fold _ _ _ prior calculated
  have positionCount := planned_positions_length H G p.w2Root scalar _ _ _ _ _ planned
  have rounds : G.k = 7 := by
    change ZK60.B6b.rowVars 76 = 7
    decide +kernel
  have checks : G.a.checks = 275 := rfl
  exact ⟨by simpa only [List.length_map, rounds] using pointCount,
    by simpa only [List.length_map, checks] using positionCount⟩

#print axioms installed_plan_sizes
#print axioms planned_positions_length
#print axioms read_old_columns_length

end TowerFold
