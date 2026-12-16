/-
Route (b1), piece [D]: the joint tower's place in the whole run's schedule.

**`run_joint`**: on `[jointBase, jointBase + jointTowerLen)` the whole-run schedule `B1RunProg.jRunSchedJ` is the
joint tower's schedule `jointTowerSchedJ jointBase (jointBase - 1)` (through the OUT-C schedule and its opening end).
With `ZkSDSched` this makes every joint reader position of `ZkSDRead.jointDrawsAt _ jointBase _` a squeeze of the
whole run (`run_joint_eps`, `run_joint_bat`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the joint `eps` position of the whole run is a squeeze of `.jointOpen`;
failure control: the position before it is not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSched

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDPlace

open ZK60 ZK60.Exec ZK60.HonestShield
open ZK60.J (blocks sites)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (RawPtSpecJ spliceSchedJ JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt (jointTowerSchedJ jointTowerLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jOutcSchedJ jOutcSchedGen jOutcOpenEndSchedJ jOutcHeadLen
  jOutcSlotsLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (jRunSchedJ jOutBase jBlkBase jInBase jSrcBase jHdrBase jTeBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSched

/-- **The whole-run schedule on the joint tower's range is the joint tower's schedule.** -/
theorem run_joint (p : ℕ) (hlo : jointBase ≤ p) (hhi : p < jointBase + jointTowerLen) :
    jRunSchedJ p = jointTowerSchedJ jointBase (jointBase - 1) p := by
  unfold jointBase jOutOpenBase at *
  unfold jRunSchedJ jOutcSchedJ jOutcSchedGen jOutcOpenEndSchedJ
  simp only [spliceSchedJ]
  unfold jOutBase jBlkBase jInBase jSrcBase jHdrBase at *
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  all_goals (congr 1 <;> omega)

private theorem jointFirstEps_lt : jointFirstEps jointBase < jointBase + jointTowerLen := by
  unfold jointFirstEps jointTowerLen ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt.jointTowerSuffixOff
    ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt.jointTowerFirstTrLen
  omega

/-- The joint `eps` position is a `.jointOpen` squeeze of the whole run. -/
theorem run_joint_eps : IsSq jRunSchedJ .jointOpen (jointFirstEps jointBase) := by
  obtain ⟨m, hm⟩ := joint_eps jointBase (jointBase - 1)
  refine ⟨m, ?_⟩
  rw [run_joint _ (by unfold jointFirstEps; omega) jointFirstEps_lt, hm]

/-- Every joint site draw is a `.stage` squeeze of the whole run. -/
theorem run_joint_bat (i : ℕ) (hi : i < sites) : IsSq jRunSchedJ .stage (jointBatPos jointBase i) := by
  obtain ⟨m, hm⟩ := joint_bat jointBase (jointBase - 1) i hi
  refine ⟨m, ?_⟩
  have hlt := jointFirstEps_lt
  unfold jointFirstEps at hlt
  rw [run_joint _ (by unfold jointBatPos; omega) (by unfold jointBatPos; omega), hm]

/-- Failure control: the position before the joint `eps` is not a `.jointOpen` squeeze of the whole run. -/
theorem run_joint_before_eps : ¬ IsSq jRunSchedJ .jointOpen (jointFirstEps jointBase - 1) := by
  rintro ⟨m, hm⟩
  have hlt := jointFirstEps_lt
  unfold jointFirstEps at hlt
  rw [run_joint _ (by unfold jointFirstEps; omega) (by unfold jointFirstEps; omega)] at hm
  exact joint_before_eps_absorb jointBase (jointBase - 1) ⟨m, hm⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jointBase ≤ jointFirstEps jointBase
  honestAccepts _ := IsSq jRunSchedJ .jointOpen (jointFirstEps jointBase) ∧
    ¬ IsSq jRunSchedJ .jointOpen (jointFirstEps jointBase - 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), by show jointBase ≤ jointFirstEps jointBase; unfold jointFirstEps; omega, run_joint_eps,
    run_joint_before_eps⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDPlace
