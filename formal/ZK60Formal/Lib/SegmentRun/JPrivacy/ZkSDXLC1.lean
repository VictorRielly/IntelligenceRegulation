/-
Native later columns to the CURRENT retained later views, part 1: generic normal forms, the joint
two-rung core, the pure joint SECOND / THIRD column getters and the joint tower at the SAME accepted run.

At the SAME accepted run, the SAME suffix tuple `tail` of the joint END composition
(`ZkSDXEnd1.zkdxEndJointAt`: the value the original encoder serializes) has as SECOND / THIRD column lists
the pure joint getters `lcJointSecond` / `lcJointThird` evaluated at the EXACT current retained Level-1 view
`D1.view y (proofCoins ..)`: its joint chain's SECOND / THIRD components `x1.2.1.2.2.2.2.1` /
`x1.2.1.2.2.2.2.2.1` (opened row values and U values), the public W2 / W3 reader positions and trees read
from the run's public answers, and the original first / second switch salts. The native r2 W3 data, pads,
U and U pads are DERIVED (`lcJointW3`): the W3 data is the carry of the CURRENT first carry head through the
SAME tail coins. The positions' domain is derived from the draw record (`colView_domain`).
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBV1
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DColView

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXLC1

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords headLaterCoins jJointW2Shp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
  (idealTowerCoins tailW2Fill tailW3Coins tailW3Fill tailBaseCoins jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams
  (JointTowerDraws BlkTowerDraws jointW2 jointW3 astJointTail blkW2 blkW3 astBlkTail towerDomain)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungFixedProg laterRungLen suffixFixedProg treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (commitTowerTreeFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt2 (ZkdxLaterHeadOpenJ ZkdxLaterHeadOpenB)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DColView (colViewCols colViewSourceFields)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.HonestShield (levelsOfV)

/-! ## Normal forms -/

/-- The retained joint tail view's SECOND component (the W2 -> W3 transition view), in closed form. -/
theorem lc_joint_view2 (jd : JointTowerDraws) (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K)
    (z : (astJointTail jd).Coins) :
    ((astJointTail jd).view D2 z).1 =
      laterView (jointW2 jd).P (jointW2 jd).G D2 (headLaterCoins (astJointTail jd) z) := rfl

/-- The retained joint tail view's THIRD component (the W3 -> W4 transition view), in closed form: the
W3 data is the carry of `D2` through the SAME tail coins and the W2 rung's own layout. -/
theorem lc_joint_view3 (jd : JointTowerDraws) (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K)
    (z : (astJointTail jd).Coins) :
    ((astJointTail jd).view D2 z).2.1 =
      laterView (jointW3 jd).P (jointW3 jd).G
        (fun i l => carryCells (jointW2 jd).P D2 (headLaterCoins (astJointTail jd) z) (tailW2Fill (astJointTail jd) z)
          ((jointW2 jd).e (i, l)))
        (tailW3Coins (astJointTail jd) z) := rfl

/-- The joint W2 rung's opened points are on its code domain. -/
theorem lc_joint_X2 (jd : JointTowerDraws) (t : Fin ZK60.J.w2.checks) :
    (jointW2 jd).P.X ((jointW2 jd).P.s t) =
      TowerColumn.pointK (K := shdP_K) jJointW2Shp.codeLog ((jointW2 jd).P.s t).val :=
  SolB1DColView.colView_domain ZK60.J.w2 (by decide) jd.w2 _ t

/-- The joint W3 rung's opened points are on its code domain. -/
theorem lc_joint_X3 (jd : JointTowerDraws) (t : Fin ZK60.J.w3.checks) :
    (jointW3 jd).P.X ((jointW3 jd).P.s t) =
      TowerColumn.pointK (K := shdP_K) jJointW3Shp.codeLog ((jointW3 jd).P.s t).val :=
  SolB1DColView.colView_domain ZK60.J.w3 (by decide) jd.w3 _ t

section Cores

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- **Joint W3 source readings (exported).** On the same inputs as the joint later-packet core, the
ORIGINAL W2 -> W3 rung's returned W3 source reads as the retained THIRD view's input: data matrix = the
carry of `D2` through the SAME tail coins and the W2 layout, pads / U / U pads = the SAME tail W3 coins. -/
theorem lcJointW3 {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (jd : JointTowerDraws) (z : (astJointTail jd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astJointTail jd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jJointW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astJointTail jd) z))
    (hpad : towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads c1.source.pads = (headLaterCoins (astJointTail jd) z).1)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : jd.w2 = ZkSDRead.laterAt ZK60.J.w2 jJointW2Shp (.inr .jointW3) u base2)
    (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K) (hH : ZkdxLaterHeadOpenJ c1 D2) :
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res H u base2
    colViewSourceFields jJointW3Shp ZK60.J.w3.foldShape.k r2.2.1.source
      (fun i l => carryCells (jointW2 jd).P D2 (headLaterCoins (astJointTail jd) z) (tailW2Fill (astJointTail jd) z)
        ((jointW2 jd).e (i, l)))
      (tailW3Coins (astJointTail jd) z) := by
  dsimp only
  have ht := ZkSDXSites.zkdxJointTail hL cs (astJointTail jd) z orig fill1 coins hc (.inr .jointW3) (.inr .jointW4)
    c1 b2 hok hu H u base2
  dsimp only at ht
  obtain ⟨⟨-, hu3, hM3, hP3⟩, -⟩ := ht
  have eL : ZkSDXRung.zkdxW jJointW2Shp u (base2 + 6) = (jointW2 jd).P.L := by
    funext i
    show _ = rowEqWeight ZK60.J.w2.foldRounds jd.w2.rho (rowBits ZK60.J.w2.foldRounds i.val)
    rw [hw2]
    rfl
  unfold ZkdxLaterHeadOpenJ at hH
  rw [hH, hpad, eL] at hM3
  have hr := SolB1DColView.colView_u_read (tailW3Coins (astJointTail jd) z)
  unfold colViewSourceFields
  refine ⟨?_, hP3, ?_, ?_⟩
  · rw [hM3]
    rfl
  · rw [hu3]
    exact hr.1
  · rw [hu3]
    exact hr.2

/-- **Joint later-columns core.** On the same inputs as the joint later-packet core (abstract first output
`c1`, tail coins `idealTowerCoins orig fill1 (astJointTail jd) z`, the W2 / W3 reader positions of `jd`):
the ENTIRE `cols` of the ORIGINAL W2 -> W3 rung is the retained-value column list of the retained tail
view's SECOND component, and that of the W3 -> W4 rung of its THIRD component, at the original trees and
the original first / second switch salts. -/
theorem lcJointCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (jd : JointTowerDraws) (z : (astJointTail jd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astJointTail jd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jJointW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astJointTail jd) z))
    (hpad : towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads c1.source.pads = (headLaterCoins (astJointTail jd) z).1)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (b1 : ℕ)
    (hod : c1.oracle = (commitTowerTreeFixedProg L hL cs (.inr .jointW2) jJointW2Shp jJointW2Shp.maskWords
      c1.source coins.firstSwitch.salts).res H1 v1 b1)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : jd.w2 = ZkSDRead.laterAt ZK60.J.w2 jJointW2Shp (.inr .jointW3) u base2)
    (hw3 : jd.w3 = ZkSDRead.laterAt ZK60.J.w3 jJointW3Shp (.inr .jointW4) u
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)))
    (D2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K) (hH : ZkdxLaterHeadOpenJ c1 D2) :
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res H u base2
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res H u base3
    r2.1.cols = colViewCols jJointW2Shp (merkleLevelsToArrays (levelsOfV v1 (jTreeDepth (.inr .jointW2)) b1))
        orig.firstSwitch.salts (fun t : Fin ZK60.J.w2.checks => (jd.w2.s t).val)
        ((astJointTail jd).view D2 z).1.2.2.1 ((astJointTail jd).view D2 z).1.2.2.2 ∧
      r3.1.cols = colViewCols jJointW3Shp
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr .jointW3)) (base2 + 6 + 2 * jJointW2Shp.rowVars)))
        orig.secondSwitch.salts (fun t : Fin ZK60.J.w3.checks => (jd.w3.s t).val)
        ((astJointTail jd).view D2 z).2.1.2.2.1 ((astJointTail jd).view D2 z).2.1.2.2.2 := by
  dsimp only
  have hC := ZkSDXCol3.zkdxColJointLaterCore hL cs jd z orig fill1 coins hc c1 b2 hok hu H1 v1 b1 hod H u base2
    hw2 hw3
  dsimp only at hC
  have hF := lcJointW3 hL cs jd z orig fill1 coins hc c1 b2 hok hu hpad H u base2 hw2 D2 hH
  dsimp only at hF
  have hs1 : coins.firstSwitch.salts = orig.firstSwitch.salts := by
    subst hc
    rfl
  have hs2 : coins.secondSwitch.salts = orig.secondSwitch.salts := by
    subst hc
    rfl
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
      c1 b2 coins.secondSwitch).res H u base2 := ⟨_, rfl⟩
  rw [← hr2] at hC hF ⊢
  have hr := SolB1DColView.colView_u_read (headLaterCoins (astJointTail jd) z)
  refine ⟨?_, ?_⟩
  · rw [hC.1, hs1, lc_joint_view2]
    exact SolB1DColView.colView_source jJointW2Shp _ _ (jointW2 jd).P (jointW2 jd).G c1.source D2
      (headLaterCoins (astJointTail jd) z) (lc_joint_X2 jd)
      ⟨hH, hpad, by rw [hu]; exact hr.1, by rw [hu]; exact hr.2⟩
  · rw [hC.2.2.1, hs2, lc_joint_view3]
    exact SolB1DColView.colView_source jJointW3Shp _ _ (jointW3 jd).P (jointW3 jd).G r2.2.1.source _
      (tailW3Coins (astJointTail jd) z) (lc_joint_X3 jd) hF

end Cores

/-! ## Projection identities of the SAME suffix tuple (joint spelling) -/

section Proj

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The joint suffix tuple's SECOND field is the original W2 -> W3 rung, spelled at the joint shapes. -/
theorem lc_end_second_joint {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (SolB1DTowerBytes.towerBytesSuffixAt hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3)
      (.inr .jointW4) (.inr .jointBaseMask) w2 b2 coins H u base).1.second =
      ((laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) w2 b2
        coins.secondSwitch).res H u base).1 :=
  ZkSDXEnd1.zkdxEnd_second hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
    (.inr .jointBaseMask) w2 b2 coins H u base

/-- The joint suffix tuple's THIRD field is the original W3 -> W4 rung on the W2 rung's output. -/
theorem lc_end_third_joint {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (SolB1DTowerBytes.towerBytesSuffixAt hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3)
      (.inr .jointW4) (.inr .jointBaseMask) w2 b2 coins H u base).1.third =
      ((laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
        ((laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) w2 b2
          coins.secondSwitch).res H u base).2.1
        ((laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) w2 b2
          coins.secondSwitch).res H u base).2.2 coins.thirdSwitch).res H u
        (base + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3))).1 :=
  ZkSDXEnd1.zkdxEnd_third hL cs .jointOpen 21 OutWire.shield3bOutJointGeo.later (.inr .jointW3) (.inr .jointW4)
    (.inr .jointBaseMask) w2 b2 coins H u base ⟨jJointW2Shp, jJointW3Shp⟩ ⟨jJointW3Shp, jJointW4Shp⟩ rfl rfl

end Proj

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins proofRetainedL1)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jInstallTowerSalts)

section Site

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig)

/-- **The pure joint SECOND column getter on the EXISTING retained Level-1 view.** Inputs: the retained
view `x1` only (the SECOND component `x1.2.1.2.2.2.2.1` of its joint chain: its opened row values
`.2.2.1` and U values `.2.2.2`), the run's public W2 reader positions and W2 tree (read from the public
answers) and the original first-switch salts. -/
noncomputable def lcJointSecond (x1 : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) : List Opened :=
  colViewCols jJointW2Shp
    (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointW2))
      (ZkSDRead.jointFirstFold ZkSDRead.jointBase + 2 * OutWire.shield3bOutJointGeo.src.rowVars)))
    salt (fun t : Fin ZK60.J.w2.checks => (((towSideAt B hdom hsh hx0).jdOf W v).w2.s t).val)
    x1.2.1.2.2.2.2.1.2.2.1 x1.2.1.2.2.2.2.1.2.2.2

/-- **The pure joint THIRD column getter on the EXISTING retained Level-1 view** (the THIRD component
`x1.2.1.2.2.2.2.2.1`), the public W3 reader positions and W3 tree, and the original second-switch salts. -/
noncomputable def lcJointThird (x1 : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) : List Opened :=
  colViewCols jJointW3Shp
    (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointW3))
      (ZkSDRead.jointSuffixPos ZkSDRead.jointBase + 6 + 2 * jJointW2Shp.rowVars)))
    salt (fun t : Fin ZK60.J.w3.checks => (((towSideAt B hdom hsh hx0).jdOf W v).w3.s t).val)
    x1.2.1.2.2.2.2.2.1.2.2.1 x1.2.1.2.2.2.2.2.1.2.2.2

/-- **Joint later-columns site.** At the SAME sample: the ORIGINAL W2 -> W3 and W3 -> W4 rungs on the
ORIGINAL joint FoldW2 output (at the tower array's stage source), ANY batch, at `jointSuffixPos jointBase`,
emit as columns the retained-value lists of the retained tail view at `DJ2` and the SAME `proofCoins`
tail, with the original salts. Input: the named head predicate. -/
theorem lc_joint_site (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (od : OracleData) (coeff uT : List Fp2)
    (huT : uT = (towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take
      ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge.jJointSrcShp.maskWords)
    (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DJ2 : Fin jJointW2Shp.rows → Fin jJointW2Shp.width → shdP_K) :
    let jd := (towSideAt B hdom hsh hx0).jdOf W v
    let u := extend (vJ B W v)
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff
      uT target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.jointSuffixPos ZkSDRead.jointBase
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res (fun _ => zeroDig) u base2
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res (fun _ => zeroDig) u base3
    let V := (astJointTail jd).view DJ2 (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2
    ZkdxLaterHeadOpenJ c1 DJ2 →
      r2.1.cols = colViewCols jJointW2Shp
          (merkleLevelsToArrays (levelsOfV v1 (jTreeDepth (.inr .jointW2))
            (base1 + 2 * OutWire.shield3bOutJointGeo.src.rowVars)))
          (jInstallTowerSalts dBase cs.2).joint.switch.firstSwitch.salts
          (fun t : Fin ZK60.J.w2.checks => (jd.w2.s t).val) V.1.2.2.1 V.1.2.2.2 ∧
        r3.1.cols = colViewCols jJointW3Shp
          (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr .jointW3)) (base2 + 6 + 2 * jJointW2Shp.rowVars)))
          (jInstallTowerSalts dBase cs.2).joint.switch.secondSwitch.salts
          (fun t : Fin ZK60.J.w3.checks => (jd.w3.s t).val) V.2.1.2.2.1 V.2.1.2.2.2 := by
  dsimp only
  intro hH
  subst huT
  have hh := ZkSDXPkt3.zkdxPkt_joint_head B hdom hsh hx0 W v x cs (.inr .jointW2) od coeff target sum eps tr H1 v1 base1
  dsimp only at hh
  have hc := congrArg Prod.snd (SolB1DTowerCoins.towerCoins_joint_installed B hdom hsh hx0 W v x cs)
  dsimp only at hc
  have hod := ZkSDXPkt3.zkdxPkt_joint_oracle hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
    ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩ coeff
    ((towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take
      ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge.jJointSrcShp.maskWords) target sum eps tr
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch H1 v1 base1
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
      ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩ coeff
      ((towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take
        ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge.jJointSrcShp.maskWords) target sum eps tr
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch).res H1 v1 base1 := ⟨_, rfl⟩
  rw [← hr1] at hh hod hH ⊢
  exact lcJointCore hL cs ((towSideAt B hdom hsh hx0).jdOf W v)
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2 (jInstallTowerSalts dBase cs.2).joint.switch
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.2 _ hc ⟨r1.2.1, r1.2.2⟩ b2 hh.1 hh.2.1 hh.2.2 H1 v1
    (base1 + 2 * OutWire.shield3bOutJointGeo.src.rowVars) hod
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointSuffixPos ZkSDRead.jointBase)
    (ZkSDXPkt3.zkdxPkt_jd_w2 B hdom hsh hx0 W v) (ZkSDXPkt3.zkdxPkt_jd_w3 B hdom hsh hx0 W v) DJ2 hH

end Site


section Run

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV1 (bvView)
open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

/-- **Generic joint END / later-columns predicate.** EXACTLY the names of `zkdxEndJointAt` (`ws` / `prep`
/ `ep` / `fw` / `idx` / native batch `nb2`, `tail` the SAME suffix tuple at `jointSuffixPos base`): the
end composition holds, and THAT `tail`'s SECOND and THIRD column lists are the values `g2` / `g3`. -/
noncomputable def lcJointAt {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jJointW4Shp.width jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (g2 g3 : List Opened) : Prop :=
  let g := OutWire.shield3bOutJointGeo
  let ws := (B1TowerJnt.jointTowerBindProg L hL source.oracle.root claims outer).res H u base
  let prep := jntPrepTuple g source claims ws.1
  let b1 := base+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites)
  let ep := (B1TowerJnt.jointTowerPrepProg L hL g source.oracle.root ws.2 prep.1.1 prep.2.2.2).res H u b1
  let b2 := b1+10
  let fw := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) g source prep.2.1 prep.2.2.1
    prep.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u b2
  let b3 := b2+(2*g.src.rowVars+B1TowerSuffix.treePtLen (.inr .jointW2))
  let idx := (B1TowerJnt.jointTowerIdxDrawProg L hL g source fw.1.2 fw.2.2).res H u b3
  let c1 : Committed := ⟨fw.2.1,fw.2.2⟩
  let nb2 := jntMakeB2 g prep.1.2 fw.1.2.point ep.1 idx.2
  let base2 := ZkSDRead.jointSuffixPos base
  let tail := SolB1DTowerBytes.towerBytesSuffixAt hL cs .jointOpen 21 g.later (.inr .jointW3) (.inr .jointW4)
    (.inr .jointBaseMask) c1 nb2 coins H u base2
  ZkSDXEnd1.zkdxEndJointAt hL cs source claims outer coins c H u base ∧
    tail.1.second.cols = g2 ∧ tail.1.third.cols = g3

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- **Joint later columns at the SAME accepted run.** `lcJointAt` at EXACTLY the arguments of
`zkdxEndJointOk` / `bvJointOk` (the actual `sourceSeal` source, the claims / outer transcript of the SAME
`outEndAt`, the sample's joint switch coins, `H = 0`, `jointBase`), with `g2` / `g3` the pure joint getters
on the EXACT current retained view and the original first / second switch salts. -/
noncomputable def lcJointOk (e : SolB1DGlobalParts.Ends) : Prop :=
  let u := extend (vJ B W v)
  let H : QB L → Dig := fun _ => zeroDig
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 H u B1ShapeIndep.jOutOpenBase
  lcJointAt hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch
    (tailBaseCoins tJ cs.1.1.2.1.2.2.2) H u ZkSDRead.jointBase
    (lcJointSecond B hdom hsh hx0 W v (bvView B hdom hsh hx0 hPins W v vd y cs)
      (jInstallTowerSalts dBase cs.2).joint.switch.firstSwitch.salts)
    (lcJointThird B hdom hsh hx0 W v (bvView B hdom hsh hx0 hPins W v vd y cs)
      (jInstallTowerSalts dBase cs.2).joint.switch.secondSwitch.salts)

include ha in
/-- **Joint later-columns theorem.** From the accepted branch's `EndsOk` alone. -/
theorem lc_joint (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    lcJointOk B hdom hsh hx0 hPins W v vd y cs e := by
  have hE := ZkSDXEnd1.zkdx_end_joint B hdom hsh W v vd y cs e he
  have hP := fun (target sum : Fp2) (trial : Tr) =>
    SolB1DPacketsAt.packetsAt_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial
  have hs := SolB1DStageSource.stageSource_joint hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
    (fun _ => zeroDig) (extend (vJ B W v)) e.stages he.1
  have hsource := congrArg (fun c : Committed => c.source) hs
  dsimp only at hsource
  have hrep := SolB1DFirstCarry.firstCarry_replace_source _ _ hsource
  have hV := SolB1DFirstCarry.firstCarry_joint_view
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y (proofCoins B hdom hsh hx0 W v cs)
  unfold ZkSDXEnd1.zkdxEndJointOk at hE
  unfold SolB1DPacketsAt.packetsAtJointOk at hP
  unfold lcJointOk lcJointAt
  dsimp only at hE hP ⊢
  generalize heo : SolB1DStageCuts.outEndAt hL cs (ZkSD2IncF.incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) e.stages.block.1
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) (extend (vJ B W v))
    B1ShapeIndep.jOutOpenBase = eo at hE hP ⊢
  refine ⟨hE, ?_⟩
  generalize hws : (B1TowerJnt.jointTowerBindProg L hL e.stages.block.1.owner.sourceSeal.source.oracle.root eo.claims
    eo.mah.2).res (fun _ => zeroDig) (extend (vJ B W v)) ZkSDRead.jointBase = ws at hP ⊢
  have hu : (jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims ws.1).2.2.1 =
      e.stages.block.1.owner.sourceSeal.source.source.u.take
        ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge.jJointSrcShp.maskWords := rfl
  generalize hprep : jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims ws.1 =
    prep at hP hu ⊢
  have hP1 := hP prep.1.1 prep.2.2.2 ws.2
  unfold SolB1DPacketsAt.packetsAtJointNativeOk at hP1
  dsimp only at hP1
  have hpos : ZkSDRead.jointFirstFold ZkSDRead.jointBase + 2 * ZkSDRead.gJ.rowVars +
      B1TowerSuffix.treePtLen (.inr .jointW2) = ZkSDRead.jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10 +
        (2 * OutWire.shield3bOutJointGeo.src.rowVars + B1TowerSuffix.treePtLen (.inr .jointW2)) := by
    unfold ZkSDRead.jointFirstFold ZkSDRead.gJ
    omega
  rw [hpos] at hP1
  rw [show ZkSDRead.jointFirstFold ZkSDRead.jointBase =
    ZkSDRead.jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10 from rfl] at hP1
  generalize hep : (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source.oracle.root ws.2 prep.1.1 prep.2.2.2).res (fun _ => zeroDig)
    (extend (vJ B W v)) (ZkSDRead.jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites)) = ep at hP1 ⊢
  rw [← hu] at hP1
  rw [hrep] at hP1 hu ⊢
  obtain ⟨hH, -, -, -⟩ := hP1
  rw [lc_end_second_joint, lc_end_third_joint]
  have hsite := lc_joint_site B hdom hsh hx0 W v (SolB1DGlobalParts.asAdm y) cs
    e.stages.block.1.owner.sourceSeal.source.oracle prep.2.1 prep.2.2.1 hu prep.1.1 prep.2.2.2 ep.1 ep.2
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointBase + (B1TowerJnt.jointOuterAbsLen + ZK60.J.sites) + 10)
  obtain ⟨h2, h3⟩ := hsite _ _ hH
  rw [h2, h3]
  unfold lcJointSecond lcJointThird
  rw [hV]
  exact ⟨rfl, rfl⟩

/-- The SAME accepted run's joint END/BASE composition, BASE view and later columns, at one `Ends`. -/
noncomputable def lcJointReady (e : SolB1DGlobalParts.Ends) : Prop :=
  ZkSDXBV1.bvJointReady B hdom hsh hx0 hPins W v vd y cs e ∧ lcJointOk B hdom hsh hx0 hPins W v vd y cs e

include ha in
/-- The accepted branch supplies one `Ends` with `EndsOk`, the joint END/BASE composition, the joint BASE
view and the joint later columns. -/
theorem lc_joint_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ lcJointReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e, he, hj⟩ := ZkSDXBV1.bv_joint_ready B hdom hsh hx0 hPins W v vd ha y cs
  exact ⟨e, he, hj, lc_joint B hdom hsh hx0 hPins W v vd ha y cs e he⟩

end Run

/-! ## Non-vacuity and the getters' own value-change control -/

/-- Raise ONE retained opened data value (row `0`, sampled position `0`) of a later transition view by 1,
keeping every other field (U sum, round words, all other opened values, all U values). -/
noncomputable def lcBump {r k q : ℕ}
    (w : shdP_K × (Fin k → shdP_K × shdP_K) × (Fin r → Fin q → shdP_K) × (Fin q → shdP_K)) :
    shdP_K × (Fin k → shdP_K × shdP_K) × (Fin r → Fin q → shdP_K) × (Fin q → shdP_K) :=
  (w.1, w.2.1, fun i t => w.2.2.1 i t + (if i.val = 0 ∧ t.val = 0 then 1 else 0), w.2.2.2)

/-- The first two lanes of a row-major extension-lane word list are the first row's lanes. -/
theorem lc_flat_head {m : ℕ} (hm : 0 < m) (f : Fin m → shdP_K) (rest : List Fp) :
    ((List.finRange m).flatMap (fun r => ZkSDXCol1.zkdxLane true (f r)) ++ rest).take 2 =
      ZkSDXCol1.zkdxLane true (f ⟨0, hm⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [List.finRange_succ, List.flatMap_cons, List.append_assoc]
  have hl : (ZkSDXCol1.zkdxLane true (f 0)).length = 2 := rfl
  rw [List.take_left' hl]
  rfl

/-- The first opened column's first two words are the first row's lanes at the first position. -/
theorem lc_cols_head {q : ℕ} (s : Shp) (tree : List (Array Dig)) (salts : ℕ → Dig) (pos : Fin q → ℕ)
    (rows : Fin s.rows → Fin q → shdP_K) (mask : Fin q → shdP_K) (hq : 0 < q) (hr : 0 < s.rows)
    (hext : ZkSDXCol1.zkdxExt s.role = true) :
    ((colViewCols s tree salts pos rows mask)[0]?).map (fun o : Opened => o.col.words.take 2) =
      some (ZkSDXCol1.zkdxLane true (rows ⟨0, hr⟩ ⟨0, hq⟩)) := by
  unfold colViewCols
  rw [List.getElem?_ofFn]
  simp only [hq, ↓reduceDIte, Option.map_some]
  unfold SolB1DColView.colViewWords
  rw [hext]
  exact congrArg some (lc_flat_head hr (fun r => rows r ⟨0, hq⟩) _)

/-- A raised value differs from the original. -/
theorem lc_bump_ne (x : shdP_K) : x + (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then 1 else 0) ≠ x := by
  show x + 1 ≠ x
  intro h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero x).symm))

section Control

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig)

/-- Change ONLY one opened data value of the CURRENT joint SECOND view, retaining every other field. -/
noncomputable def lcJointShift2 (x : proofRetainedL1 B hdom hsh hx0 W v) : proofRetainedL1 B hdom hsh hx0 W v :=
  (x.1, ((x.2.1.1, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1,
    (lcBump x.2.1.2.2.2.2.1, x.2.1.2.2.2.2.2)), x.2.2))

/-- Change ONLY one opened data value of the CURRENT joint THIRD view, retaining every other field. -/
noncomputable def lcJointShift3 (x : proofRetainedL1 B hdom hsh hx0 W v) : proofRetainedL1 B hdom hsh hx0 W v :=
  (x.1, ((x.2.1.1, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1,
    (x.2.1.2.2.2.2.1, (lcBump x.2.1.2.2.2.2.2.1, x.2.1.2.2.2.2.2.2))), x.2.2))

/-- The SAME full joint SECOND getter detects that single retained value change, for any view and salts. -/
theorem lc_joint_failure2 (x : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) :
    lcJointSecond B hdom hsh hx0 W v (lcJointShift2 B hdom hsh hx0 W v x) salt ≠
      lcJointSecond B hdom hsh hx0 W v x salt := by
  intro h
  have hm := congrArg (fun l : List Opened => (l[0]?).map (fun o : Opened => o.col.words.take 2)) h
  have e1 : (((lcJointSecond B hdom hsh hx0 W v (lcJointShift2 B hdom hsh hx0 W v x) salt)[0]?).map
      (fun o : Opened => o.col.words.take 2)) =
      some (ZkSDXCol1.zkdxLane true ((lcBump x.2.1.2.2.2.2.1).2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩)) :=
    lc_cols_head _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have e2 : (((lcJointSecond B hdom hsh hx0 W v x salt)[0]?).map (fun o : Opened => o.col.words.take 2)) =
      some (ZkSDXCol1.zkdxLane true (x.2.1.2.2.2.2.1.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩)) :=
    lc_cols_head _ _ _ _ _ _ (by decide) (by decide) (by decide)
  exact lc_bump_ne _ (SolB1DColView.colView_lanes_injective (Option.some.inj (e1.symm.trans (hm.trans e2))))

/-- The SAME full joint THIRD getter detects that single retained value change, for any view and salts. -/
theorem lc_joint_failure3 (x : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) :
    lcJointThird B hdom hsh hx0 W v (lcJointShift3 B hdom hsh hx0 W v x) salt ≠
      lcJointThird B hdom hsh hx0 W v x salt := by
  intro h
  have hm := congrArg (fun l : List Opened => (l[0]?).map (fun o : Opened => o.col.words.take 2)) h
  have e1 : (((lcJointThird B hdom hsh hx0 W v (lcJointShift3 B hdom hsh hx0 W v x) salt)[0]?).map
      (fun o : Opened => o.col.words.take 2)) =
      some (ZkSDXCol1.zkdxLane true ((lcBump x.2.1.2.2.2.2.2.1).2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩)) :=
    lc_cols_head _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have e2 : (((lcJointThird B hdom hsh hx0 W v x salt)[0]?).map (fun o : Opened => o.col.words.take 2)) =
      some (ZkSDXCol1.zkdxLane true (x.2.1.2.2.2.2.2.1.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩)) :=
    lc_cols_head _ _ _ _ _ _ (by decide) (by decide) (by decide)
  exact lc_bump_ne _ (SolB1DColView.colView_lanes_injective (Option.some.inj (e1.symm.trans (hm.trans e2))))

end Control

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the joint END/BASE composition, BASE view and BOTH joint later
column equations at one `Ends`, for every admitted input, verdict and installed full coin. The joint
getters' own one-retained-value change control is INSIDE the specification (scope: a getter control, not a
protocol refusal and not the final decomposition NV). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit), ∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      (∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB), ∃ e : SolB1DGlobalParts.Ends,
        SolB1DGlobalParts.EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (SolB1DGlobalParts.asAdm y) cs
          (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        lcJointReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
      ∀ (x1 : proofRetainedL1 B admDom admSh ⟨x⟩ W v) (salt : ℕ → Dig),
        lcJointSecond B admDom admSh ⟨x⟩ W v (lcJointShift2 B admDom admSh ⟨x⟩ W v x1) salt ≠
            lcJointSecond B admDom admSh ⟨x⟩ W v x1 salt ∧
          lcJointThird B admDom admSh ⟨x⟩ W v (lcJointShift3 B admDom admSh ⟨x⟩ W v x1) salt ≠
            lcJointThird B admDom admSh ⟨x⟩ W v x1 salt

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v, ha, fun vd y cs =>
    lc_joint_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs,
    fun x1 salt => ⟨lc_joint_failure2 B admDom admSh ⟨admX⟩ W v x1 salt,
      lc_joint_failure3 B admDom admSh ⟨admX⟩ W v x1 salt⟩⟩

/-- The SAME full joint getters distinguish the single changed retained value. -/
theorem nonVacuity_discriminates {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
    {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (W : Unit) (v : Fin (B.FM W).k → Dig) (x1 : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) :
    lcJointSecond B hdom hsh hx0 W v (lcJointShift2 B hdom hsh hx0 W v x1) salt ≠
      lcJointSecond B hdom hsh hx0 W v x1 salt :=
  lc_joint_failure2 B hdom hsh hx0 W v x1 salt

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXLC1
