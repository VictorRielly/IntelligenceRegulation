/-
Route (b1), piece [D]: every position the tower draw readers of `ZkSDRead` read is a SQUEEZE of the right
transcript in the fixed tower programs' own schedules.

* Joint first rung (`B1TowerJnt.jointTowerSchedJ b tip`): the site draws (`jointBatPos`, on `.stage`), `eps`, every
  fold round's point, every query squeeze, the scalar and every `(a, u)` pair of `draws` (on `.jointOpen`).
* Block first rung (`B1TowerBlk.blockTowerSchedJ k b tip`): the same positions (`blkBatPos` on `.stage`, the rest on
  `.blkOpen`).
* Later rungs (`B1TowerSuffix.laterRungSchedJ tk T tid b tip`): `eps`, the fold points, the query squeezes, `draws`;
  base line (`baseLineSchedJ`): `λ` and the query squeezes; the suffix (`suffixSchedJ`) is the W2 rung, then the W3
  rung, then the base line (`suffix_w2`, `suffix_w3`, `suffix_base`), and each first-rung schedule is its suffix
  schedule on the suffix range (`joint_suffix`, `blk_suffix`).

With `SliceSpecJ` (a squeeze's answer is the vector's value at its position) this pins each draw of the records
`ZkSDRead.jointDrawsAt` / `blkDrawsAt` to the run.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the joint `eps` position is a squeeze; failure control: the position
before it is an absorb.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDRead

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDSched

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.HonestShield
open ZK60.J (blocks sites)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.J.Blk (laterV2)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (RawPtSpecJ spliceSchedJ rawPtSpecToJ JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (foldSchedJ absVecSchedJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen laterRungLen laterRungSchedJ baseLineSchedJ suffixSchedJ
  drawsSchedJ suffixLen baseLineLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt (jointOuterAbsLen jointTowerIdxDrawLen jointTowerSchedJ
  jointTowerSchedGen jointTowerBindSchedJ jointTowerPrepSchedJ jointTowerFoldW2SchedJ jointTowerIdxDrawSchedJ
  jointTowerEndSchedJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk (blkTowerClaims blockTowerIdxDrawLen blockTowerSchedJ
  blockTowerSchedGen blockTowerBindSchedJ blockTowerPrepSchedJ blockTowerFoldW2SchedJ blockTowerIdxDrawSchedJ
  blockTowerEndSchedJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead

/-- Position `p` of schedule `S` is a squeeze on transcript `tk`. -/
def IsSq (S : ℕ → RawPtSpecJ) (tk : JTrTag) (p : ℕ) : Prop := ∃ m, S p = .squeeze tk m

/-! ## 1. Later rungs and the base line -/

section Later

variable (tk : JTrTag) (T : Trans) (tid : JTreeId) (b tip : ℕ)

theorem later_eps : IsSq (laterRungSchedJ tk T tid b tip) tk (b + 5) := by
  unfold laterRungSchedJ
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem later_rho (j : ℕ) (hj : j < T.src.rowVars) :
    IsSq (laterRungSchedJ tk T tid b tip) tk (b + 6 + 2 * j + 1) := by
  unfold laterRungSchedJ
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply, foldSchedJ]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem later_idx (i : ℕ) (hi : i < (T.src.checks + 3) / 4) :
    IsSq (laterRungSchedJ tk T tid b tip) tk (b + laterIdxOff T.src tid + i) := by
  unfold laterRungSchedJ laterIdxOff
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply, squeezeVecSched]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem later_draws (i : ℕ) (hi : i < 1 + 2 * T.src.checks) :
    IsSq (laterRungSchedJ tk T tid b tip) tk (b + laterDrawOff T.src tid + 1 + i) := by
  unfold laterRungSchedJ laterDrawOff laterIdxOff
  simp only [IsSq, spliceSchedJ, Function.comp_apply, drawsSchedJ, jointTowerIdxDrawLen, blockTowerIdxDrawLen]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

variable (s : Shp)

theorem base_lam : IsSq (baseLineSchedJ tk s tid b tip) tk (b + treePtLen tid + 4) := by
  unfold baseLineSchedJ
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem base_idx (i : ℕ) (hi : i < (s.checks + 3) / 4) :
    IsSq (baseLineSchedJ tk s tid b tip) tk (b + treePtLen tid + 7 + i) := by
  unfold baseLineSchedJ
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply, squeezeVecSched]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

end Later

section Suffix

variable (tk : JTrTag) (G : LaterGeo) (t3 t4 tM : JTreeId) (b tip p : ℕ)

theorem suffix_w2 (hp : p < b + laterRungLen ⟨G.w2, G.w3⟩ t3) :
    suffixSchedJ tk G t3 t4 tM b tip p = laterRungSchedJ tk ⟨G.w2, G.w3⟩ t3 b tip p := by
  unfold suffixSchedJ spliceSchedJ
  rw [if_pos hp]

theorem suffix_w3 (hlo : b + suffixW3Off G t3 ≤ p) (hp : p < b + suffixBaseOff G t3 t4) :
    suffixSchedJ tk G t3 t4 tM b tip p =
      laterRungSchedJ tk ⟨G.w3, G.w4⟩ t4 (b + suffixW3Off G t3) (b + suffixW3Off G t3 - 1) p := by
  unfold suffixBaseOff suffixW3Off at *
  unfold suffixSchedJ spliceSchedJ
  rw [if_neg (by omega), if_pos (by omega)]

theorem suffix_base (hlo : b + suffixBaseOff G t3 t4 ≤ p) :
    suffixSchedJ tk G t3 t4 tM b tip p =
      baseLineSchedJ tk G.w4 tM (b + suffixBaseOff G t3 t4) (b + suffixBaseOff G t3 t4 - 1) p := by
  unfold suffixBaseOff suffixW3Off at *
  unfold suffixSchedJ spliceSchedJ
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [Nat.add_assoc]

end Suffix

/-! ## 2. The joint first rung -/

section Joint

variable (b tip : ℕ)

private theorem gJ_rv : gJ.rowVars = 5 := by decide

theorem joint_bat (i : ℕ) (hi : i < sites) : IsSq (jointTowerSchedJ b tip) .stage (jointBatPos b i) := by
  unfold jointTowerSchedJ jointTowerSchedGen jointTowerBindSchedJ jointBatPos
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply, squeezeVecSched]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem joint_eps : IsSq (jointTowerSchedJ b tip) .jointOpen (jointFirstEps b) := by
  unfold jointTowerSchedJ jointTowerSchedGen jointTowerPrepSchedJ jointFirstEps
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem joint_rho (j : ℕ) (hj : j < gJ.rowVars) :
    IsSq (jointTowerSchedJ b tip) .jointOpen (jointFirstFold b + 2 * j + 1) := by
  rw [gJ_rv] at hj
  have h5 := gJ_rv
  unfold gJ at h5
  unfold jointTowerSchedJ jointTowerSchedGen jointTowerFoldW2SchedJ jointFirstFold
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply, foldSchedJ]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem joint_idx (i : ℕ) (hi : i < (gJ.checks + 3) / 4) :
    IsSq (jointTowerSchedJ b tip) .jointOpen (jointIdxPos b + i) := by
  unfold jointTowerSchedJ jointTowerSchedGen jointTowerIdxDrawSchedJ jointIdxPos jointFirstFold gJ
  unfold gJ at hi
  simp only [IsSq, spliceSchedJ, Function.comp_apply, squeezeVecSched, jointTowerIdxDrawLen]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem joint_draws (i : ℕ) (hi : i < 1 + 2 * gJ.checks) :
    IsSq (jointTowerSchedJ b tip) .jointOpen (jointDrawPos b + 1 + i) := by
  unfold jointTowerSchedJ jointTowerSchedGen jointTowerIdxDrawSchedJ jointDrawPos jointIdxPos jointFirstFold
    jointTowerIdxDrawLen gJ
  unfold gJ at hi
  simp only [IsSq, spliceSchedJ, Function.comp_apply, drawsSchedJ, jointTowerIdxDrawLen, blockTowerIdxDrawLen]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

/-- On the suffix range the joint schedule is the suffix schedule at `jointSuffixPos b`. -/
theorem joint_suffix (p : ℕ) (hlo : jointSuffixPos b ≤ p)
    (hhi : p < jointSuffixPos b + suffixLen shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
      (.inr .jointBaseMask)) :
    jointTowerSchedJ b tip p = suffixSchedJ .jointOpen shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
      (.inr .jointBaseMask) (jointSuffixPos b) (jointSuffixPos b - 1) p := by
  unfold jointSuffixPos jointFirstFold gJ at *
  unfold jointTowerSchedJ jointTowerSchedGen jointTowerEndSchedJ
  simp only [spliceSchedJ]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

end Joint

/-! ## 3. The block first rung -/

section Blk

variable (k : Fin blocks) (b tip : ℕ)

theorem blk_bat (i : ℕ) (hi : i < blkTowerClaims) : IsSq (blockTowerSchedJ k b tip) .stage (blkBatPos b i) := by
  unfold blockTowerSchedJ blockTowerSchedGen blockTowerBindSchedJ blkBatPos
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply, squeezeVecSched]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem blk_eps : IsSq (blockTowerSchedJ k b tip) .blkOpen (blkFirstEps b) := by
  unfold blockTowerSchedJ blockTowerSchedGen blockTowerPrepSchedJ blkFirstEps
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem blk_rho (j : ℕ) (hj : j < gB.k) :
    IsSq (blockTowerSchedJ k b tip) .blkOpen (blkFirstFold b + 2 * j + 1) := by
  unfold gB at hj
  unfold blockTowerSchedJ blockTowerSchedGen blockTowerFoldW2SchedJ blkFirstFold
  simp only [IsSq, spliceSchedJ, spliceSched, Function.comp_apply, foldSchedJ]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem blk_idx (i : ℕ) (hi : i < (gB.a.checks + 3) / 4) :
    IsSq (blockTowerSchedJ k b tip) .blkOpen (blkIdxPos k b + i) := by
  unfold gB at hi
  unfold blockTowerSchedJ blockTowerSchedGen blockTowerIdxDrawSchedJ blkIdxPos blkFirstFold gB
  simp only [IsSq, spliceSchedJ, Function.comp_apply, squeezeVecSched, blockTowerIdxDrawLen]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

theorem blk_draws (i : ℕ) (hi : i < 1 + 2 * gB.a.checks) :
    IsSq (blockTowerSchedJ k b tip) .blkOpen (blkDrawPos k b + 1 + i) := by
  unfold gB at hi
  unfold blockTowerSchedJ blockTowerSchedGen blockTowerIdxDrawSchedJ blkDrawPos blkIdxPos blkFirstFold gB
    blockTowerIdxDrawLen
  simp only [IsSq, spliceSchedJ, Function.comp_apply, drawsSchedJ, jointTowerIdxDrawLen, blockTowerIdxDrawLen]
  split_ifs <;> first | omega | exact ⟨_, rfl⟩

/-- On the suffix range the block schedule is the suffix schedule at `blkSuffixPos k b`. -/
theorem blk_suffix (p : ℕ) (hlo : blkSuffixPos k b ≤ p)
    (hhi : p < blkSuffixPos k b + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))) :
    blockTowerSchedJ k b tip p = suffixSchedJ .blkOpen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
      (.inr (.blkBaseMask k)) (blkSuffixPos k b) (blkSuffixPos k b - 1) p := by
  unfold blkSuffixPos blkFirstFold gB at *
  unfold blockTowerSchedJ blockTowerSchedGen blockTowerEndSchedJ
  simp only [spliceSchedJ]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

end Blk

/-! ## 4. Non-vacuity -/

/-- Failure control: the position before the joint `eps` is an absorb, not a squeeze. -/
theorem joint_before_eps_absorb (b tip : ℕ) : ¬ IsSq (jointTowerSchedJ b tip) .jointOpen (jointFirstEps b - 1) := by
  rintro ⟨m, hm⟩
  unfold jointTowerSchedJ jointTowerSchedGen jointTowerPrepSchedJ jointFirstEps at hm
  simp only [spliceSchedJ, spliceSched, Function.comp_apply] at hm
  split_ifs at hm <;> first | omega | cases hm

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises b := 0 ≤ b
  honestAccepts b := IsSq (jointTowerSchedJ b (b - 1)) .jointOpen (jointFirstEps b) ∧
    ¬ IsSq (jointTowerSchedJ b (b - 1)) .jointOpen (jointFirstEps b - 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), le_rfl, joint_eps 0 (0 - 1), joint_before_eps_absorb 0 (0 - 1)⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDSched
