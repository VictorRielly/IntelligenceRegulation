import TowerFirstReadback
import TowerFirstAfter

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 580000
set_option maxRecDepth 128

namespace TowerFold

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (Dig HIn Tr MTag Fp2 ascii)
open ZK60.B6b.TowerExec (FirstGeo Role FirstRungP Batch WTerm firstBatchW blockT3)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 oldColsR)
open CpuMerkleAuthenticate (RustDigest)
open SlotIrEval (toWord)
open private TowerColumn.generatorsView from TowerOldLoop

def viewFirstRung (proof : replay_first.DecodedFirst) : FirstRungP :=
  ⟨toExecDig proof.w2_root, ⟨toWord proof.mask_sum, proof.rounds.val.map modelRound⟩,
    proof.columns.val.map TowerColumn.pairView⟩

private theorem option_pure {α : Type} (x : α) : (pure x : Option α) = some x := rfl

def fromPlanned (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (nLog : Nat) (allow : Bool) (aRoot hRoot : Dig) (cols : List ZK60.B6b.TowerExec.OldCol)
    (weighted : List WTerm) (plan : Planned) : Option Batch := do
  let (eps, point, target, positions, t) := plan
  guard (positions.length = cols.length)
  let generators ← oldColsR lrV2 H tags G aRoot hRoot point positions cols
  firstBatchW H nLog G.a G.uWords G.w2 (blockT3 H t target generators)
    (ascii "b6b-w2-bat-weights") eps target point weighted generators allow

theorem replay_after_scalar_schedule (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (nLog : Nat) (allow : Bool) (aRoot hRoot : Dig) (p : FirstRungP) (weighted : List WTerm)
    (scalar : Option (Fp2 × List Fp2 × Fp2 × Tr)) :
    (planModel H G p.w2Root scalar).bind (fromPlanned H tags G nLog allow aRoot hRoot p.cols weighted) =
      scalar.bind (replayAfterScalar lrV2 H tags G nLog allow aRoot hRoot p weighted) := by
  cases scalar with
  | none => rfl
  | some result =>
    obtain ⟨eps, point, target, t⟩ := result
    let query := ((t.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices
      H G.a.checks G.a.domain)
    have left : planModel H G p.w2Root (some (eps, point, target, t)) =
        query.map (fun (positions, ending) => (eps, point, target, positions, ending)) := by
      simp only [planModel, Option.bind_eq_bind, Option.bind_some]
      change query.bind (fun x => pure (eps, point, target, x.1, x.2)) = _
      cases query <;> rfl
    rw [left]
    cases selected : query with
    | none =>
      simp only [Option.bind_some, replayAfterScalar]
      change none = (do let (pos, tr) ← query; _)
      rw [selected]
      rfl
    | some opened =>
      obtain ⟨positions, after⟩ := opened
      simp only [Option.bind_some, fromPlanned, replayAfterScalar]
      change _ = (do let (pos, tr) ← query; _)
      rw [selected]
      rfl

theorem read_checked_old_columns {Backend : Type} (impl : cpu_merkle_authenticate.MerkleHash Backend)
    (backend : Backend) (H : HIn → Dig) (agrees : CpuMerkleAuthenticate.HashAgrees impl backend H)
    (tags : Role → MTag) (G : FirstGeo) (wire : old_columns.FirstShapes)
    (shape : TowerColumn.FirstShapesAgree tags G wire) (aRoot hRoot : RustDigest)
    (point : Slice field.Fp2) (pointLength : point.len = wire.rounds)
    (positions : Slice Usize) (opened : Slice old_columns.OldPair) :
    (do
      let result ← old_columns.read_old_columns impl backend wire aRoot hRoot point positions opened
      ok (TowerColumn.generatorsView result)) =
    ok (do
      guard ((positions.val.map UScalar.val).length = (opened.val.map TowerColumn.pairView).length)
      oldColsR lrV2 H tags G (toExecDig aRoot) (toExecDig hRoot) (point.val.map toWord)
        (positions.val.map UScalar.val) (opened.val.map TowerColumn.pairView)) := by
  by_cases length : positions.length = opened.length
  · rw [TowerColumn.read_old_columns_refines impl backend H agrees tags G wire shape aRoot hRoot point pointLength
      positions opened length]
    have valid : (positions.val.map UScalar.val).length = (opened.val.map TowerColumn.pairView).length := by
      simpa only [List.length_map, Slice.length] using length
    simp [guard, valid]
  · have refused : positions.len ≠ opened.len := fun h => length (congrArg UScalar.val h)
    have valid : ¬ (positions.val.map UScalar.val).length = (opened.val.map TowerColumn.pairView).length := by
      simpa only [List.length_map, Slice.length] using length
    have different : positions.val.length ≠ opened.val.length := length
    simp [old_columns.read_old_columns, TowerColumn.generatorsView, refused, guard, different]

theorem planned_retains_point (H : HIn → Dig) (G : FirstGeo) (w2Root : Dig)
    (scalar : Option (Fp2 × List Fp2 × Fp2 × Tr)) (eps target : Fp2) (point : List Fp2)
    (positions : List Nat) (t : Tr)
    (plan : planModel H G w2Root scalar = some (eps, point, target, positions, t)) :
    ∃ prior, scalar = some (eps, point, target, prior) := by
  simp only [planModel, Option.bind_eq_bind] at plan
  obtain ⟨⟨e, pt, tg, prior⟩, earlier, next⟩ := Option.bind_eq_some_iff.mp plan
  change (Tr.challengeIndices H _ _ _).bind _ = _ at next
  obtain ⟨⟨ps, t'⟩, _, exactNext⟩ := Option.bind_eq_some_iff.mp next
  have same : (e, pt, tg, ps, t') = (eps, point, target, positions, t) := Option.some.inj exactNext
  have eEq : e = eps := congrArg Prod.fst same
  have pEq : pt = point := congrArg (fun x : Planned => x.2.1) same
  have tEq : tg = target := congrArg (fun x : Planned => x.2.2.1) same
  exact ⟨prior, by simpa only [eEq, pEq, tEq] using earlier⟩

#print axioms replay_after_scalar_schedule
#print axioms read_checked_old_columns
#print axioms planned_retains_point

end TowerFold
