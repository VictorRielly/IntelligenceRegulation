/-
Native later columns to the CURRENT retained later views, part 2: ALL 26 compact block towers and the
combined statement over the SAME accepted run.

For every block `k`, at the SAME `claimsPinAt e k` witness (original chain entry `before`, emitted frame,
native A/M/H prefix, body, end and retained source `p`), the SAME suffix tuple `tail` of the block END
composition (`ZkSDXEnd2.zkdxEndBlockAt` at the actual A / H outputs, claims `p.data.1`, outer transcript
`p.tr`, `blkBase k`) has as SECOND / THIRD column lists the pure block getters `lcBlockSecond` /
`lcBlockThird` evaluated at the EXACT current retained Level-1 view: its compact chain's SECOND / THIRD
components `(x1.2.2 k).2.2.2.2.1` / `(x1.2.2 k).2.2.2.2.2.1`, the public reader positions and trees, and the
original first / second switch salts. The SAME witness also carries the complete CURRENT first packet and
the BASE view. The lower helper `lc_block_lower` takes the current retained source datum as its only named
input; the same-run theorem discharges it with `claimsPin_at`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXLC1
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBV2
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXLC2

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords headLaterCoins jBlockW2Shp jBlockSrcShp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
  (idealTowerCoins tailW2Fill tailW3Coins tailW3Fill tailBaseCoins jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (BlkTowerDraws blkW2 blkW3 astBlkTail towerDomain)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungFixedProg laterRungLen suffixFixedProg treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (commitTowerTreeFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt2 (ZkdxLaterHeadOpenB)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DColView (colViewCols colViewSourceFields)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXLC1 (lcBump lc_cols_head lc_bump_ne)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.HonestShield (levelsOfV)
open ZK60.B6b.TowerExec (BlockSrc)

/-! ## Normal forms -/

/-- The retained block tail view's SECOND component, in closed form. -/
theorem lc_block_view2 (bd : BlkTowerDraws) (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K)
    (z : (astBlkTail bd).Coins) :
    ((astBlkTail bd).view D2 z).1 =
      laterView (blkW2 bd).P (blkW2 bd).G D2 (headLaterCoins (astBlkTail bd) z) := rfl

/-- The retained block tail view's THIRD component, in closed form. -/
theorem lc_block_view3 (bd : BlkTowerDraws) (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K)
    (z : (astBlkTail bd).Coins) :
    ((astBlkTail bd).view D2 z).2.1 =
      laterView (blkW3 bd).P (blkW3 bd).G
        (fun i l => carryCells (blkW2 bd).P D2 (headLaterCoins (astBlkTail bd) z) (tailW2Fill (astBlkTail bd) z)
          ((blkW2 bd).e (i, l)))
        (tailW3Coins (astBlkTail bd) z) := rfl

theorem lc_block_X2 (bd : BlkTowerDraws) (t : Fin w2V2.checks) :
    (blkW2 bd).P.X ((blkW2 bd).P.s t) =
      TowerColumn.pointK (K := shdP_K) jBlockW2Shp.codeLog ((blkW2 bd).P.s t).val :=
  SolB1DColView.colView_domain w2V2 (by decide) bd.w2 _ t

theorem lc_block_X3 (bd : BlkTowerDraws) (t : Fin w3V2.checks) :
    (blkW3 bd).P.X ((blkW3 bd).P.s t) =
      TowerColumn.pointK (K := shdP_K) jBlockW3Shp.codeLog ((blkW3 bd).P.s t).val :=
  SolB1DColView.colView_domain w3V2 (by decide) bd.w3 _ t

section Cores

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- **Block W3 source readings (exported).** The ORIGINAL W2 -> W3 rung's returned W3 source reads as the
retained THIRD view's input: data = carry of `D2` through the SAME tail coins and the W2 layout; pads / U /
U pads = the SAME tail W3 coins. -/
theorem lcBlockW3 {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (bd : BlkTowerDraws) (k : Fin ZK60.J.blocks) (z : (astBlkTail bd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astBlkTail bd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jBlockW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astBlkTail bd) z))
    (hpad : towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads c1.source.pads = (headLaterCoins (astBlkTail bd) z).1)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : bd.w2 = ZkSDRead.laterAt w2V2 jBlockW2Shp (.inr (.blkW3 k)) u base2)
    (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K) (hH : ZkdxLaterHeadOpenB c1 D2) :
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res H u base2
    colViewSourceFields jBlockW3Shp w3V2.foldShape.k r2.2.1.source
      (fun i l => carryCells (blkW2 bd).P D2 (headLaterCoins (astBlkTail bd) z) (tailW2Fill (astBlkTail bd) z)
        ((blkW2 bd).e (i, l)))
      (tailW3Coins (astBlkTail bd) z) := by
  dsimp only
  have ht := ZkSDXSites.zkdxBlockTail hL cs (astBlkTail bd) z orig fill1 coins hc (.inr (.blkW3 k)) (.inr (.blkW4 k))
    c1 b2 hok hu H u base2
  dsimp only at ht
  obtain ⟨⟨-, hu3, hM3, hP3⟩, -⟩ := ht
  have eL : ZkSDXRung.zkdxW jBlockW2Shp u (base2 + 6) = (blkW2 bd).P.L := by
    funext i
    show _ = rowEqWeight w2V2.foldRounds bd.w2.rho (rowBits w2V2.foldRounds i.val)
    rw [hw2]
    rfl
  unfold ZkdxLaterHeadOpenB at hH
  rw [hH, hpad, eL] at hM3
  have hr := SolB1DColView.colView_u_read (tailW3Coins (astBlkTail bd) z)
  unfold colViewSourceFields
  refine ⟨?_, hP3, ?_, ?_⟩
  · rw [hM3]
    rfl
  · rw [hu3]
    exact hr.1
  · rw [hu3]
    exact hr.2

/-- **Block later-columns core** (any `k`): the ENTIRE `cols` of the ORIGINAL W2 -> W3 and W3 -> W4 rungs
are the retained-value column lists of the retained tail view's SECOND and THIRD components. -/
theorem lcBlockCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bd : BlkTowerDraws) (z : (astBlkTail bd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astBlkTail bd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jBlockW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astBlkTail bd) z))
    (hpad : towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads c1.source.pads = (headLaterCoins (astBlkTail bd) z).1)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (b1 : ℕ)
    (hod : c1.oracle = (commitTowerTreeFixedProg L hL cs (.inr (.blkW2 k)) jBlockW2Shp jBlockW2Shp.maskWords
      c1.source coins.firstSwitch.salts).res H1 v1 b1)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : bd.w2 = ZkSDRead.laterAt w2V2 jBlockW2Shp (.inr (.blkW3 k)) u base2)
    (hw3 : bd.w3 = ZkSDRead.laterAt w3V2 jBlockW3Shp (.inr (.blkW4 k)) u
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))))
    (D2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K) (hH : ZkdxLaterHeadOpenB c1 D2) :
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res H u base2
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res H u base3
    r2.1.cols = colViewCols jBlockW2Shp (merkleLevelsToArrays (levelsOfV v1 (jTreeDepth (.inr (.blkW2 k))) b1))
        orig.firstSwitch.salts (fun t : Fin w2V2.checks => (bd.w2.s t).val)
        ((astBlkTail bd).view D2 z).1.2.2.1 ((astBlkTail bd).view D2 z).1.2.2.2 ∧
      r3.1.cols = colViewCols jBlockW3Shp
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkW3 k))) (base2 + 6 + 2 * jBlockW2Shp.rowVars)))
        orig.secondSwitch.salts (fun t : Fin w3V2.checks => (bd.w3.s t).val)
        ((astBlkTail bd).view D2 z).2.1.2.2.1 ((astBlkTail bd).view D2 z).2.1.2.2.2 := by
  dsimp only
  have hC := ZkSDXCol3.zkdxColBlockLaterCore hL cs k bd z orig fill1 coins hc c1 b2 hok hu H1 v1 b1 hod H u base2
    hw2 hw3
  dsimp only at hC
  have hF := lcBlockW3 hL cs bd k z orig fill1 coins hc c1 b2 hok hu hpad H u base2 hw2 D2 hH
  dsimp only at hF
  have hs1 : coins.firstSwitch.salts = orig.firstSwitch.salts := by
    subst hc
    rfl
  have hs2 : coins.secondSwitch.salts = orig.secondSwitch.salts := by
    subst hc
    rfl
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
      c1 b2 coins.secondSwitch).res H u base2 := ⟨_, rfl⟩
  rw [← hr2] at hC hF ⊢
  have hr := SolB1DColView.colView_u_read (headLaterCoins (astBlkTail bd) z)
  refine ⟨?_, ?_⟩
  · rw [hC.1, hs1, lc_block_view2]
    exact SolB1DColView.colView_source jBlockW2Shp _ _ (blkW2 bd).P (blkW2 bd).G c1.source D2
      (headLaterCoins (astBlkTail bd) z) (lc_block_X2 bd)
      ⟨hH, hpad, by rw [hu]; exact hr.1, by rw [hu]; exact hr.2⟩
  · rw [hC.2.2.1, hs2, lc_block_view3]
    exact SolB1DColView.colView_source jBlockW3Shp _ _ (blkW3 bd).P (blkW3 bd).G r2.2.1.source _
      (tailW3Coins (astBlkTail bd) z) (lc_block_X3 bd) hF

/-- The block suffix tuple's SECOND field, spelled at the block shapes. -/
theorem lc_end_second_block {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (SolB1DTowerBytes.towerBytesSuffixAt hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k))
      (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) w2 b2 coins H u base).1.second =
      ((laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) w2 b2
        coins.secondSwitch).res H u base).1 :=
  ZkSDXEnd1.zkdxEnd_second hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
    (.inr (.blkBaseMask k)) w2 b2 coins H u base

/-- The block suffix tuple's THIRD field, spelled at the block shapes. -/
theorem lc_end_third_block {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    (SolB1DTowerBytes.towerBytesSuffixAt hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k))
      (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) w2 b2 coins H u base).1.third =
      ((laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
        ((laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) w2 b2
          coins.secondSwitch).res H u base).2.1
        ((laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) w2 b2
          coins.secondSwitch).res H u base).2.2 coins.thirdSwitch).res H u
        (base + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)))).1 :=
  ZkSDXEnd1.zkdxEnd_third hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k))
    (.inr (.blkBaseMask k)) w2 b2 coins H u base ⟨jBlockW2Shp, jBlockW3Shp⟩ ⟨jBlockW3Shp, jBlockW4Shp⟩ rfl rfl

end Cores

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins proofRetainedL1)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayBlock)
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

/-- **The pure block `k` SECOND column getter on the EXISTING retained Level-1 view.** Inputs: the
retained view `x1` only (the SECOND component `(x1.2.2 k).2.2.2.2.1` of block `k`'s compact chain), the
run's public W2 reader positions and block W2 tree, the block index `k` and the original first-switch salts. -/
noncomputable def lcBlockSecond (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (salt : ℕ → Dig) : List Opened :=
  colViewCols jBlockW2Shp
    (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr (.blkW2 k)))
      (ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) + 2 * jBlockSrcShp.rowVars)))
    salt (fun t : Fin w2V2.checks => (((towSideAt B hdom hsh hx0).bdOf W v k).w2.s t).val)
    (x1.2.2 k).2.2.2.2.1.2.2.1 (x1.2.2 k).2.2.2.2.1.2.2.2

/-- **The pure block `k` THIRD column getter on the EXISTING retained Level-1 view** (the THIRD component
`(x1.2.2 k).2.2.2.2.2.1`), the public W3 reader positions and block W3 tree, and the original second-switch
salts. -/
noncomputable def lcBlockThird (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (salt : ℕ → Dig) : List Opened :=
  colViewCols jBlockW3Shp
    (merkleLevelsToArrays (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr (.blkW3 k)))
      (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k) + 6 + 2 * jBlockW2Shp.rowVars)))
    salt (fun t : Fin w3V2.checks => (((towSideAt B hdom hsh hx0).bdOf W v k).w3.s t).val)
    (x1.2.2 k).2.2.2.2.2.1.2.2.1 (x1.2.2 k).2.2.2.2.2.1.2.2.2

/-- **Block `k` later-columns site.** At the SAME sample, ANY H draw `bga` and a union source equal to the
tower array at `bga`: the ORIGINAL W2 -> W3 / W3 -> W4 rungs on the ORIGINAL block FoldW2 output, ANY
batch, at `blkSuffixPos k (blkBase k)`, emit as columns the retained-value lists of the retained tail view at
`DB2` and the SAME `proofCoins` tail, with the original salts. Input: the named head predicate. -/
theorem lc_block_site (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (source : SourceRows)
    (hs : source = towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga)
    (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch)
    (DB2 : Fin jBlockW2Shp.rows → Fin jBlockW2Shp.width → shdP_K) :
    let bd := (towSideAt B hdom hsh hx0).bdOf W v k
    let u := extend (vJ B W v)
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp source coeff
      target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res (fun _ => zeroDig) u base2
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res (fun _ => zeroDig) u base3
    let V := (astBlkTail bd).view DB2 ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2
    ZkdxLaterHeadOpenB c1 DB2 →
      r2.1.cols = colViewCols jBlockW2Shp
          (merkleLevelsToArrays (levelsOfV v1 (jTreeDepth (.inr (.blkW2 k))) (base1 + 2 * jBlockSrcShp.rowVars)))
          ((jInstallTowerSalts dBase cs.2).compact k).tower.firstSwitch.salts
          (fun t : Fin w2V2.checks => (bd.w2.s t).val) V.1.2.2.1 V.1.2.2.2 ∧
        r3.1.cols = colViewCols jBlockW3Shp
          (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkW3 k))) (base2 + 6 + 2 * jBlockW2Shp.rowVars)))
          ((jInstallTowerSalts dBase cs.2).compact k).tower.secondSwitch.salts
          (fun t : Fin w3V2.checks => (bd.w3.s t).val) V.2.1.2.2.1 V.2.1.2.2.2 := by
  dsimp only
  intro hH
  subst hs
  have hh := ZkSDXPkt3.zkdxPkt_block_head B hdom hsh hx0 W v x cs k bga (.inr (.blkW2 k)) coeff target sum eps tr
    H1 v1 base1
  dsimp only at hh
  have hc := congrArg Prod.snd (SolB1DTowerCoins.towerCoins_block_installed B hdom hsh hx0 W v x cs k)
  dsimp only at hc
  have hod := ZkSDXPkt3.zkdxPkt_block_oracle hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp
    (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) coeff target sum eps tr
    ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower H1 v1 base1
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp
      (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) coeff target sum eps tr
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower).res H1 v1 base1 := ⟨_, rfl⟩
  rw [← hr1] at hh hod hH ⊢
  exact lcBlockCore hL cs k ((towSideAt B hdom hsh hx0).bdOf W v k)
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2 ((jInstallTowerSalts dBase cs.2).compact k).tower
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.2 _ hc ⟨r1.2.1, r1.2.2⟩ b2 hh.1 hh.2.1 hh.2.2 H1 v1
    (base1 + 2 * jBlockSrcShp.rowVars) hod
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k))
    (ZkSDXPkt3.zkdxPkt_bd_w2 B hdom hsh hx0 W v k) (ZkSDXPkt3.zkdxPkt_bd_w3 B hdom hsh hx0 W v k) DB2 hH

end Site

section Run

open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (ClaimsSourceData claimsRetainedSource)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV1 (bvView bv_tail_base)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBV2 (bv_committed_oracle)

/-- **Generic block `k` END / later-columns predicate.** EXACTLY the names of `zkdxEndBlockAt` (`ws` /
`prep` / `ep` / `fw` / `idx` / native batch `nb2`, `tail` the SAME suffix tuple at `blkSuffixPos k base`): the
end composition holds, and THAT `tail`'s SECOND and THIRD column lists are the values `g2` / `g3`. -/
noncomputable def lcBlockAt {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jBlockW4Shp.width jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (g2 g3 : List Opened) : Prop :=
  let g := TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21
  let ws := (B1TowerBlk.blockTowerBindProg L hL a.oracle.root h.oracle.root
    (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H u base
  let prep := B1TowerBlk.blkPrepTuple g (ProverBlockTower.unionShape g) a h claims ws.1
  let b1 := base+(4+B1TowerBlk.blkTowerClaims)
  let ep := (B1TowerBlk.blockTowerPrepProg L hL g a.oracle.root h.oracle.root ws.2 prep.2.1.1 prep.2.2.2).res H u b1
  let b2 := b1+17
  let fw := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) g (ProverBlockTower.unionShape g) prep.1
    prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2 coins).res H u b2
  let b3 := b2+(2*(ProverBlockTower.unionShape g).rowVars+B1TowerSuffix.treePtLen (.inr (.blkW2 k)))
  let idx := (B1TowerBlk.blockTowerIdxDrawProg L hL g a h fw.1.2 fw.2.2).res H u b3
  let c1 : Committed := ⟨fw.2.1,fw.2.2⟩
  let nb2 := B1TowerBlk.blkMakeB2 g prep.2.1.2 fw.1.2.point ep.1 idx.2
  let base2 := ZkSDRead.blkSuffixPos k base
  let tail := SolB1DTowerBytes.towerBytesSuffixAt hL cs .blkOpen 21 ZK60.J.Blk.laterV2 (.inr (.blkW3 k))
    (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) c1 nb2 coins H u base2
  ZkSDXEnd2.zkdxEndBlockAt hL cs k a h claims outer coins c H u base ∧
    tail.1.second.cols = g2 ∧ tail.1.third.cols = g3

/-- **Joint bridge to the first-packet continuation.** Under `lcJointAt`, the explicit native tail carried
by the ORIGINAL first-packet parts (`SolB1DFirstPacket.firstPacketJointParts`, the tail the original whole
encoder call consumes) has the SAME SECOND / THIRD column lists `g2` / `g3` (its suffix base `b4` is the end
composition's `base2`). -/
theorem lc_parts_joint_at {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jJointW4Shp.width jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (g2 g3 : List Opened)
    (hl : ZkSDXLC1.lcJointAt hL cs source claims outer coins c H u base g2 g3) :
    (SolB1DFirstPacket.firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4)
        (.inr .jointBaseMask) source claims outer coins H u base).tail.1.second.cols = g2 ∧
      (SolB1DFirstPacket.firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4)
        (.inr .jointBaseMask) source claims outer coins H u base).tail.1.third.cols = g3 := by
  unfold ZkSDXLC1.lcJointAt ZkSDXEnd1.zkdxEndJointAt at hl
  dsimp only at hl
  obtain ⟨⟨hb4, -⟩, h2, h3⟩ := hl
  unfold SolB1DFirstPacket.firstPacketJointParts
  dsimp only
  rw [hb4]
  exact ⟨h2, h3⟩

/-- **Block bridge to the first-packet continuation.** Under `lcBlockAt`, the explicit native tail carried by
the ORIGINAL compact first-packet parts (`SolB1DFirstPacket.firstPacketBlockParts`) has the SAME SECOND /
THIRD column lists. -/
theorem lc_parts_block_at {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (c : ZK60.B6b.BaseCoins shdP_K jBlockW4Shp.width jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (g2 g3 : List Opened)
    (hl : lcBlockAt hL cs k a h claims outer coins c H u base g2 g3) :
    (SolB1DFirstPacket.firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k))
        (.inr (.blkBaseMask k)) a h claims outer coins H u base).tail.1.second.cols = g2 ∧
      (SolB1DFirstPacket.firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k))
        (.inr (.blkBaseMask k)) a h claims outer coins H u base).tail.1.third.cols = g3 := by
  unfold lcBlockAt ZkSDXEnd2.zkdxEndBlockAt at hl
  dsimp only at hl
  obtain ⟨⟨hb4, -⟩, h2, h3⟩ := hl
  unfold SolB1DFirstPacket.firstPacketBlockParts
  dsimp only
  rw [hb4]
  exact ⟨h2, h3⟩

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

/-- **Block `k` later columns at ANY prefix state and outer transcript** (the lower helper's statement):
`lcBlockAt` at the ACTUAL A / H outputs of the original prefix programs from `before` at the ACTUAL config
(`ZkSD2IncF.incCfg cfg vd`, an abbreviation of the spelled `shieldConfigR lrV2 (dInstStatic cfg vd)`), the
claims `data.1` of a source datum, `outer`, the sample's own tower and BASE coins and `blkBase k`, with
`g2` / `g3` the pure block getters on the EXACT current retained view and the original salts. -/
noncomputable def lcBlockLowerOk (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr) : Prop :=
  let u := extend (vJ B W v)
  let H : QB L → Dig := fun _ => zeroDig
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let C := LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg vd)
  let prefixBase := B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val
  let am := (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C s k
    before).res H u prefixBase
  let hh := (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res H u
    (prefixBase + B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  let a : Committed := ⟨B1StageProg.blkSrcA (s.middle k), am.2.1⟩
  let h : Committed := ⟨B1StageProg.blkSrcH (s.middle k) hh.1, hh.2.1⟩
  lcBlockAt hL cs k a h data.1 outer (s.middle k).tower (tailBaseCoins (tB k) (cs.1.1.2.2 k).2.2.2) H u
    (ZkSDRead.blkBase k)
    (lcBlockSecond B hdom hsh hx0 W v (bvView B hdom hsh hx0 hPins W v vd y cs) k
      ((jInstallTowerSalts dBase cs.2).compact k).tower.firstSwitch.salts)
    (lcBlockThird B hdom hsh hx0 W v (bvView B hdom hsh hx0 hPins W v vd y cs) k
      ((jInstallTowerSalts dBase cs.2).compact k).tower.secondSwitch.salts)

include ha in
/-- **Block later columns, lower helper.** For ANY prefix state and outer transcript, at claims `data.1`
where `data` is the CURRENT retained source datum (the named temporary lower input `hs`). -/
theorem lc_block_lower (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr)
    (hs : claimsRetainedSource B hdom hsh hx0 W v vd
      (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) =
        some data) :
    lcBlockLowerOk B hdom hsh hx0 hPins W v vd y cs k before data outer := by
  have hE := ZkSDXEnd2.zkdx_end_block B W v vd y cs k before data.1 outer
  have hP := fun (target sum : Fp2) (trial : Tr) =>
    SolB1DPacketsAt.packetsAt_block_at B hdom hsh hx0 hPins W v vd ha y cs e he k before outer target sum trial
  have hV := SolB1DFirstCarry.firstCarry_block_view
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y (proofCoins B hdom hsh hx0 W v cs) k
  unfold ZkSDXEnd2.zkdxEndBlockOk at hE
  unfold SolB1DPacketsAt.packetsAtBlockPrefixOk at hP
  unfold lcBlockLowerOk
  dsimp only at hE hP ⊢
  generalize ham : (B1StageProg.jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k)))
    (LeafRuleRun.shieldConfigR LeafRuleExec.lrV2 (B1RunProg.dInstStatic cfg vd))
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) k before).res (fun _ => zeroDig)
    (extend (vJ B W v)) (B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val) = am at hE hP ⊢
  generalize hhh : (B1StageProg.jBlkDrawHProg L hL cs (.inr (.blkH k))
    (dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs) k am.2.1.root am.2.2.getRoot am.1).res
    (fun _ => zeroDig) (extend (vJ B W v))
    (B1RunProg.jBlkBase + B1StageProg.jBlkLen * k.val +
      B1StageProg.jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k)))) = hh at hE hP ⊢
  obtain ⟨hbga, hun, hEnd⟩ := hE
  unfold lcBlockAt
  refine ⟨hEnd, ?_⟩
  rw [hbga] at hun ⊢
  have hun1 := hun (ZkSDRead.fpAt (extend (vJ B W v)) (ZkSDRead.blkBatPos (ZkSDRead.blkBase k) 0)
    B1TowerBlk.blkTowerClaims)
  have eA := bv_committed_oracle (B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k)) am.2.1
  have eH := bv_committed_oracle (B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)) hh.2.1
  rw [eA, eH]
  have hbd := SolB1DClaimsWeights.claims_weights_bind_draws hL am.2.1.root hh.2.1.root (data.1.a.map Prod.snd)
    (data.1.h.map Prod.snd) outer (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)
  rw [hbd]
  generalize hws : (B1TowerBlk.blockTowerBindProg L hL am.2.1.root hh.2.1.root (data.1.a.map Prod.snd)
    (data.1.h.map Prod.snd) outer).res (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k) = ws
  generalize hprep : B1TowerBlk.blkPrepTuple (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21) (ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21))
    ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k), am.2.1⟩ ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k), hh.2.1⟩ data.1 (ZkSDRead.fpAt (extend (vJ B W v)) (ZkSDRead.blkBatPos (ZkSDRead.blkBase k) 0) B1TowerBlk.blkTowerClaims) = prep
  have hprepS : B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
      ⟨B1StageProg.blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k), am.2.1⟩ ⟨B1StageProg.blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k), hh.2.1⟩ data.1 (ZkSDRead.fpAt (extend (vJ B W v)) (ZkSDRead.blkBatPos (ZkSDRead.blkBase k) 0) B1TowerBlk.blkTowerClaims) = prep := hprep
  have hsrc : prep.1 = towerArrayBlock hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs k (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) := by
    rw [← hprepS]
    exact hun1
  obtain ⟨-, data', hd', hP2⟩ := hP prep.2.1.1 prep.2.2.2 ws.2
  obtain rfl : data = data' := (Option.some.inj (hd'.symm.trans hs)).symm
  dsimp only at hP2
  rw [SolB1DClaimsWeights.claims_weights_bind_draws hL am.2.1.root hh.2.1.root data.2.1 data.2.2 outer
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)] at hP2
  rw [hprepS] at hP2
  have hk : ZkSDRead.gB.k = jBlockSrcShp.rowVars := by decide +kernel
  have hpos : ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) + 2 * ZkSDRead.gB.k + treePtLen (.inr (.blkW2 k)) =
      ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims) + 17 +
        (2 * jBlockSrcShp.rowVars + treePtLen (.inr (.blkW2 k))) := by
    rw [hk]
    unfold ZkSDRead.blkFirstFold
    omega
  rw [hpos] at hP2
  rw [show ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) =
    ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims) + 17 from rfl] at hP2
  rw [← ZkSDXEnd2.zkdxEnd_union, ← ZkSDXEnd2.zkdxEnd_gB]
  generalize hep : (B1TowerBlk.blockTowerPrepProg L hL ZkSDRead.gB am.2.1.root hh.2.1.root ws.2 prep.2.1.1
    prep.2.2.2).res (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims)) =
    ep at hP2 ⊢
  unfold SolB1DPacketsAt.packetsAtBlockNativeOk at hP2
  obtain ⟨hH, -, -, -⟩ := hP2
  rw [lc_end_second_block, lc_end_third_block]
  have hsite := lc_block_site B hdom hsh hx0 W v (SolB1DGlobalParts.asAdm y) cs k
    (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k) prep.1 hsrc prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims) + 17)
  obtain ⟨h2, h3⟩ := hsite _ _ hH
  rw [h2, h3]
  unfold lcBlockSecond lcBlockThird
  rw [hV]
  exact ⟨rfl, rfl⟩

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin (claimsPinNativeOk claimsPinPrepOk)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (claimsRetainedBlock)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)

/-- **Block `k` later columns at the SAME accepted run.** EXACTLY the witness of `claimsPinAt e k` (the
original chain entry `before`, its emitted frame, the native A/M/H/body/end, the retained source `p.data`, its
uniqueness, map and `ClRel` facts), and at THAT `before`, claims `p.data.1` and outer transcript `p.tr` (the
SAME `(before, p)` the original end call hands to the compact tower): the complete CURRENT first packet with
its original whole encoder call, the BASE view, and the SECOND / THIRD later columns. -/
noncomputable def lcBlockOk (e : SolB1DGlobalParts.Ends) (k : Fin ZK60.J.blocks) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (SolB1DGlobalParts.asAdm y) cs
  let C := incCfg cfg vd
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
  ∃ (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (q : WireRun.RunState Committed × ZK60.Lib.SegmentRun.JRunInterface.Frame × Dig)
    (p : SolB1DClaimsPin.ClaimsPinData) (act : Bool) (t : Tr),
    sourceCustody s.prepared before ∧
    ((B1StageProg.jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (B1RunProg.dInstStatic cfg vd)) s k active before
      ws).res (fun _ => zeroDig) u (B1RunProg.jBlkBase+B1StageProg.jBlkLen*k.val)).1 = some q ∧
    e.stages.block.2.1[k.val]? = some q.2.1 ∧
    claimsPinNativeOk hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
      (LeafRuleRunC.shieldBad (B1RunProg.dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
      (B1RunProg.jBlkBase+B1StageProg.jBlkLen*k.val) p ∧
    (B1StageProg.jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res (fun _ => zeroDig) u
      (blkB0 k) = (some (p.sps,p.cur),p.mask,p.tr) ∧
    claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some p.cur.acc.claims ∧
    claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some p.data ∧
    (∀ data, claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data → data = p.data) ∧
    mapShieldClaims p.cur.acc.claims.a p.cur.acc.claims.h (C.middle k).logupSumClaim = some p.data.1 ∧
    ZkSDBSel.ClRel p.cur.acc.claims (ZkSDBSel.blkClAt (C.middle k) k u (blkBgaU u k) (blkB0 k)) ∧
    (∀ (a h : Committed) (outer : Tr), claimsPinPrepOk B hdom hsh hx0 W v vd x1 k x2 p.data a h outer) ∧
    SolB1DFirstPacket.firstPacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k C before p.data p.tr ∧
    ZkSDXBV2.bvBlockLowerOk B hdom hsh hx0 hPins W v vd y cs k before p.data p.tr ∧
    lcBlockLowerOk B hdom hsh hx0 hPins W v vd y cs k before p.data p.tr

include ha in
/-- **Block later-columns theorem, every block.** From the accepted branch's `EndsOk` alone: the
`claimsPinAt` witness is constructed by `claimsPin_at`, and its retained source discharges the lower
helpers' named input internally (first packet, BASE view and later columns at the SAME witness). -/
theorem lc_block (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) :
    lcBlockOk B hdom hsh hx0 hPins W v vd y cs e k := by
  have hc := SolB1DClaimsPin.claimsPin_at B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold SolB1DClaimsPin.claimsPinAt at hc
  obtain ⟨active, before, ws, q, p, act, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hc
  unfold lcBlockOk
  exact ⟨active, before, ws, q, p, act, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    SolB1DFirstPacket.firstPacket_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k (incCfg cfg vd)
      before p.data h7 p.tr,
    ZkSDXBV2.bv_block_lower B hdom hsh hx0 hPins W v vd ha y cs e he k before p.data p.tr h7,
    lc_block_lower B hdom hsh hx0 hPins W v vd ha y cs e he k before p.data p.tr h7⟩

/-- **LATER COLUMNS, combined.** One `Ends` of the accepted run carries ALL 27 complete CURRENT first
packets with their original encoder calls (`firstPacketReady`), the END/BASE composition and BASE views
(`bvReady`), the joint SECOND / THIRD columns and, for EVERY block, the first packet, BASE view and SECOND /
THIRD columns at the SAME `claimsPinAt` witness. -/
noncomputable def lcReady (e : SolB1DGlobalParts.Ends) : Prop :=
  SolB1DFirstPacket.firstPacketReady B hdom hsh hx0 hPins W v vd y cs e ∧
  ZkSDXBV2.bvReady B hdom hsh hx0 hPins W v vd y cs e ∧
  ZkSDXLC1.lcJointOk B hdom hsh hx0 hPins W v vd y cs e ∧
  ∀ k : Fin ZK60.J.blocks, lcBlockOk B hdom hsh hx0 hPins W v vd y cs e k

include ha in
/-- The accepted branch supplies one `Ends` with `EndsOk` and the combined statement; no new premise. -/
theorem lc_ready :
    ∃ e : SolB1DGlobalParts.Ends,
      SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (SolB1DGlobalParts.asAdm y) cs
        (fun _ => zeroDig) (extend (vJ B W v)) e ∧ lcReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e, he, hb⟩ := ZkSDXBV2.bv_ready B hdom hsh hx0 hPins W v vd ha y cs
  have hcv : SolB1DColView.colViewReady B hdom hsh hx0 hPins W v vd y cs e :=
    ⟨hb.2.1, fun st od => SolB1DColView.colView_joint_first B hdom hsh hx0 hPins W v vd ha y cs e he st od,
      fun k before st od => SolB1DColView.colView_block_first B hdom hsh hx0 hPins W v vd ha y cs k before st od⟩
  exact ⟨e, he,
    ⟨hcv, SolB1DFirstPacket.firstPacket_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he,
      fun k => SolB1DFirstPacket.firstPacket_pinned B hdom hsh hx0 hPins W v vd ha y cs e he k⟩,
    hb, ZkSDXLC1.lc_joint B hdom hsh hx0 hPins W v vd ha y cs e he,
    fun k => lc_block B hdom hsh hx0 hPins W v vd ha y cs e he k⟩

end Run

/-! ## Non-vacuity and the block getters' own value-change control -/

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

/-- Change ONLY one opened data value of block `k0`'s CURRENT SECOND view, retaining every other field
(all other blocks unchanged). -/
noncomputable def lcBlockShift2 (x : proofRetainedL1 B hdom hsh hx0 W v) (k0 : Fin ZK60.J.blocks) :
    proofRetainedL1 B hdom hsh hx0 W v :=
  (x.1, (x.2.1, fun k => if k = k0 then
    ((x.2.2 k).1, (x.2.2 k).2.1, (x.2.2 k).2.2.1, (x.2.2 k).2.2.2.1,
      (lcBump (x.2.2 k).2.2.2.2.1, (x.2.2 k).2.2.2.2.2)) else x.2.2 k))

/-- Change ONLY one opened data value of block `k0`'s CURRENT THIRD view, retaining every other field. -/
noncomputable def lcBlockShift3 (x : proofRetainedL1 B hdom hsh hx0 W v) (k0 : Fin ZK60.J.blocks) :
    proofRetainedL1 B hdom hsh hx0 W v :=
  (x.1, (x.2.1, fun k => if k = k0 then
    ((x.2.2 k).1, (x.2.2 k).2.1, (x.2.2 k).2.2.1, (x.2.2 k).2.2.2.1,
      ((x.2.2 k).2.2.2.2.1, (lcBump (x.2.2 k).2.2.2.2.2.1, (x.2.2 k).2.2.2.2.2.2))) else x.2.2 k))

/-- The SAME full block `k0` SECOND getter detects that single retained value change. -/
theorem lc_block_failure2 (x : proofRetainedL1 B hdom hsh hx0 W v) (k0 : Fin ZK60.J.blocks) (salt : ℕ → Dig) :
    lcBlockSecond B hdom hsh hx0 W v (lcBlockShift2 B hdom hsh hx0 W v x k0) k0 salt ≠
      lcBlockSecond B hdom hsh hx0 W v x k0 salt := by
  intro h
  have hm := congrArg (fun l : List Opened => (l[0]?).map (fun o : Opened => o.col.words.take 2)) h
  have hk : (lcBlockShift2 B hdom hsh hx0 W v x k0).2.2 k0 =
      ((x.2.2 k0).1, (x.2.2 k0).2.1, (x.2.2 k0).2.2.1, (x.2.2 k0).2.2.2.1,
        (lcBump (x.2.2 k0).2.2.2.2.1, (x.2.2 k0).2.2.2.2.2)) := ite_eq_left rfl
  have e1 : (((lcBlockSecond B hdom hsh hx0 W v (lcBlockShift2 B hdom hsh hx0 W v x k0) k0 salt)[0]?).map
      (fun o : Opened => o.col.words.take 2)) =
      some (ZkSDXCol1.zkdxLane true
        (((lcBlockShift2 B hdom hsh hx0 W v x k0).2.2 k0).2.2.2.2.1.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩)) :=
    lc_cols_head _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have e2 : (((lcBlockSecond B hdom hsh hx0 W v x k0 salt)[0]?).map (fun o : Opened => o.col.words.take 2)) =
      some (ZkSDXCol1.zkdxLane true ((x.2.2 k0).2.2.2.2.1.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩)) :=
    lc_cols_head _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hv := SolB1DColView.colView_lanes_injective (Option.some.inj (e1.symm.trans (hm.trans e2)))
  rw [hk] at hv
  exact lc_bump_ne _ hv

/-- The SAME full block `k0` THIRD getter detects that single retained value change. -/
theorem lc_block_failure3 (x : proofRetainedL1 B hdom hsh hx0 W v) (k0 : Fin ZK60.J.blocks) (salt : ℕ → Dig) :
    lcBlockThird B hdom hsh hx0 W v (lcBlockShift3 B hdom hsh hx0 W v x k0) k0 salt ≠
      lcBlockThird B hdom hsh hx0 W v x k0 salt := by
  intro h
  have hm := congrArg (fun l : List Opened => (l[0]?).map (fun o : Opened => o.col.words.take 2)) h
  have hk : (lcBlockShift3 B hdom hsh hx0 W v x k0).2.2 k0 =
      ((x.2.2 k0).1, (x.2.2 k0).2.1, (x.2.2 k0).2.2.1, (x.2.2 k0).2.2.2.1,
        ((x.2.2 k0).2.2.2.2.1, (lcBump (x.2.2 k0).2.2.2.2.2.1, (x.2.2 k0).2.2.2.2.2.2))) := ite_eq_left rfl
  have e1 : (((lcBlockThird B hdom hsh hx0 W v (lcBlockShift3 B hdom hsh hx0 W v x k0) k0 salt)[0]?).map
      (fun o : Opened => o.col.words.take 2)) =
      some (ZkSDXCol1.zkdxLane true
        (((lcBlockShift3 B hdom hsh hx0 W v x k0).2.2 k0).2.2.2.2.2.1.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩)) :=
    lc_cols_head _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have e2 : (((lcBlockThird B hdom hsh hx0 W v x k0 salt)[0]?).map (fun o : Opened => o.col.words.take 2)) =
      some (ZkSDXCol1.zkdxLane true ((x.2.2 k0).2.2.2.2.2.1.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩)) :=
    lc_cols_head _ _ _ _ _ _ (by decide) (by decide) (by decide)
  have hv := SolB1DColView.colView_lanes_injective (Option.some.inj (e1.symm.trans (hm.trans e2)))
  rw [hk] at hv
  exact lc_bump_ne _ hv

end Control

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL accepting deployed vectors realize the combined LATER COLUMNS statement (all 27 CURRENT first
packets, END/BASE composition, BASE views, joint and all 26 block SECOND / THIRD column equations at the
SAME witnesses) at one `Ends`, for every admitted input, verdict and installed full coin. The getters' own
one-retained-value change controls (joint SECOND / THIRD and every block's SECOND / THIRD) are INSIDE the
specification (scope: getter controls, not a protocol refusal and not the final decomposition NV). -/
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
        lcReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
      ∀ (x1 : proofRetainedL1 B admDom admSh ⟨x⟩ W v) (salt : ℕ → Dig),
        ZkSDXLC1.lcJointSecond B admDom admSh ⟨x⟩ W v (ZkSDXLC1.lcJointShift2 B admDom admSh ⟨x⟩ W v x1) salt ≠
            ZkSDXLC1.lcJointSecond B admDom admSh ⟨x⟩ W v x1 salt ∧
          ZkSDXLC1.lcJointThird B admDom admSh ⟨x⟩ W v (ZkSDXLC1.lcJointShift3 B admDom admSh ⟨x⟩ W v x1) salt ≠
            ZkSDXLC1.lcJointThird B admDom admSh ⟨x⟩ W v x1 salt ∧
          ∀ k : Fin ZK60.J.blocks,
            lcBlockSecond B admDom admSh ⟨x⟩ W v (lcBlockShift2 B admDom admSh ⟨x⟩ W v x1 k) k salt ≠
                lcBlockSecond B admDom admSh ⟨x⟩ W v x1 k salt ∧
              lcBlockThird B admDom admSh ⟨x⟩ W v (lcBlockShift3 B admDom admSh ⟨x⟩ W v x1 k) k salt ≠
                lcBlockThird B admDom admSh ⟨x⟩ W v x1 k salt

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX, rfl, ?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v, ha, _⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v, ha, fun vd y cs =>
    lc_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs,
    fun x1 salt => ⟨ZkSDXLC1.lc_joint_failure2 B admDom admSh ⟨admX⟩ W v x1 salt,
      ZkSDXLC1.lc_joint_failure3 B admDom admSh ⟨admX⟩ W v x1 salt,
      fun k => ⟨lc_block_failure2 B admDom admSh ⟨admX⟩ W v x1 k salt,
        lc_block_failure3 B admDom admSh ⟨admX⟩ W v x1 k salt⟩⟩⟩

/-- The SAME full block getters distinguish the single changed retained value, at every block. -/
theorem nonVacuity_discriminates {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
    {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
    {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
    (W : Unit) (v : Fin (B.FM W).k → Dig) (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (salt : ℕ → Dig) :
    lcBlockSecond B hdom hsh hx0 W v (lcBlockShift2 B hdom hsh hx0 W v x1 k) k salt ≠
      lcBlockSecond B hdom hsh hx0 W v x1 k salt :=
  lc_block_failure2 B hdom hsh hx0 W v x1 k salt

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXLC2
