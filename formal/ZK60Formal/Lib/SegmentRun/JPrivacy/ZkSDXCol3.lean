/-
The 54 ORIGINAL later-rung column lists. For the joint tower and every block tower, at the SAME
`r1`, `c1`, `b2`, `r2`, `r3`, sample coins, tree ids and bases as `ZkSDXPkt3.zkdx_joint_packets` /
`zkdx_block_packets`: the ENTIRE `LaterP.cols` of `r2` (W2 -> W3) and of `r3` (W3 -> W4) is the
restorer list over the CURRENT `w2` / `w3` reader positions (all, in order, duplicates included)
at the native readings of the SAME `c1` source (for `r2`) and the SAME `r2.2.1` source (for
`r3`), the original commitment trees at their exact offsets and the original `firstSwitch` /
`secondSwitch` salts; `LaterP.nextRoot` is the next original commitment root at
`rungbase + 6 + 2 src.rowVars`. Validity, U, pads and openings are derived internally.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXPkt3
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DFirstBatch
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXBase2
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXCol1

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol3

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows sourceRowsOk OracleData SwitchCoins)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth
  jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
  (idealExtWords headLaterCoins jJointSrcShp jJointW2Shp jBlockSrcShp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp
  idealTowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (JointTowerDraws BlkTowerDraws astJointTail astBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungFixedProg laterRungLen treePtLen decodeChIdx_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (commitTowerTreeFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (commitTowerTreeFixedProg_ptLen chIdxFixedProg_ptLen
  drawsFixedProg_ptLen decodeChIdx_lt)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (foldRoundsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins (towerCoinsU)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint towerArrayBlock)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXBase1 (zkdxRead)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXPkt1 (zkdxPktIdx zkdxPktIdxPos)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol1 (zkdxCol zkdxCols zkdxCol_open zkdxCol_meta zkdxCols_openAt
  zkdxCols_ofFn zkdxWantU)
open private openAt from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape

section Generic

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-! ## 1. One ORIGINAL later rung -/

/-- The ORIGINAL later rung's emitted columns are the original opening loop at its decoded
positions, and its emitted next root is its next oracle's root. -/
theorem zkdxColLater_res {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H v base).1.cols =
        (openAt data (zkdxPktIdx T tid v base)).getD [] ∧
      ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H v base).1.nextRoot =
        ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H v base).2.1.oracle.root := by
  unfold laterRungFixedProg
  rw [PProg.res_andThen H v _ _ 5 base (B1TowerOps.trAbsOpsFixedProg_ptLen L hL tk _ _ _)]
  rw [PProg.res_andThen H v _ _ 1 (base + 5) (trChallengeFp2Keyed_ptLen L (by omega) tk.key _)]
  rw [show base + 5 + 1 = base + 6 by omega]
  rw [PProg.res_andThen H v _ _ (2 * T.src.rowVars) (base + 6) (foldRoundsFixedProg_ptLen L hL tk _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tid) _ (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rw [PProg.res_andThen H v _ _ 1 _ (trAbsorbKeyed_ptLen L hL tk.key _ _ _ _)]
  rw [PProg.res_andThen H v _ _ ((T.src.checks + 3) / 4) _ (chIdxFixedProg_ptLen L (by omega) tk _ _ _)]
  rw [PProg.res_andThen H v _ _ (1 + 2 * T.src.checks) _
    (trAbsOpsFixedProg_pad_ptLen hL tk (1 + 2 * T.src.checks) _ _ _)]
  rw [PProg.res_andThen H v _ _ (2 + 2 * T.src.checks) _ (drawsFixedProg_ptLen L hL tk _ _ _ _ _ _)]
  rw [B1PackRes.chIdxFixedProg_res]
  exact ⟨rfl, rfl⟩

/-- The later rung's decoded positions are the CURRENT `laterAt` reader positions. -/
theorem zkdxCol_later_idx (a : Rung) (T : Trans) (tid : JTreeId) (u : ℕ → Dig) (b : ℕ)
    (hc : a.checks = T.src.checks) (hk : a.codeLog = T.src.codeLog) :
    zkdxPktIdx T tid u b = List.ofFn (fun t : Fin a.checks => ((ZkSDRead.laterAt a T.src tid u b).s t).val) := by
  have he : zkdxPktIdx T tid u b = ZkSDRead.idxAt u (b + ZkSDRead.laterIdxOff T.src tid) a.checks (2 ^ a.codeLog) := by
    unfold zkdxPktIdx ZkSDRead.idxAt
    rw [hc, hk, show zkdxPktIdxPos T tid b = b + ZkSDRead.laterIdxOff T.src tid by
      unfold zkdxPktIdxPos ZkSDRead.laterIdxOff; omega]
    rfl
  have hl : (zkdxPktIdx T tid u b).length = a.checks := by
    rw [hc]
    exact decodeChIdx_length _ _ _ (by rw [List.length_map, List.length_range])
  have hb : ∀ p ∈ zkdxPktIdx T tid u b, p < 2 ^ a.codeLog := by
    rw [hk]
    exact decodeChIdx_lt T.src.codeLog T.src.checks _
  refine (SolB1DFirstBatch.firstBatch_positions_reader _ a.checks a.codeLog hl hb).trans ?_
  rw [he]
  rfl

/-- **One ORIGINAL later rung's columns and next root.** For ANY committed input whose oracle is
the original fixed-answer commitment of its own source (tree `tidD` at depth `s.codeLog`, salts
`saltD`, offset `bD`) and whose source passes the original `sourceRowsOk`, ANY batch, coins and
tree id: the ENTIRE `cols` is the restorer list over the CURRENT `laterAt a` positions at the
input's own readings, tree and salts; `nextRoot` is the next original root at
`base + 6 + 2 s.rowVars`. -/
theorem zkdxColLater {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (s next : Shp) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (tidD : JTreeId) (hdD : s.codeLog = jTreeDepth tidD) (saltD : ℕ → Dig) (HD : QB L → Dig)
    (vD : ℕ → Dig) (bD : ℕ)
    (hod : data.oracle = (commitTowerTreeFixedProg L hL cs tidD s s.maskWords data.source saltD).res HD vD bD)
    (hok : sourceRowsOk s data.source = true) (hu : zkdxWantU s.role = true → s.maskWords ≤ s.width)
    (a : Rung) (hc : a.checks = s.checks) (hk : a.codeLog = s.codeLog) :
    ((laterRungFixedProg L hL cs tk nttLog ⟨s, next⟩ tid data batch coins).res H v base).1.cols =
        zkdxCols s s.maskWords (merkleLevelsToArrays (levelsOfV vD (jTreeDepth tidD) bD)) saltD
          (fun t : Fin a.checks => ((ZkSDRead.laterAt a s tid v base).s t).val)
          (towerRowsMatrix s.rows s.width data.source.data) (towerRowsMatrix s.rows s.pads data.source.pads)
          (zkdxRead (n := s.maskWords) (data.source.u.take s.maskWords))
          (zkdxRead (n := s.pads) (data.source.u.drop s.maskWords)) ∧
      ((laterRungFixedProg L hL cs tk nttLog ⟨s, next⟩ tid data batch coins).res H v base).1.nextRoot =
        (levelsOfV v (jTreeDepth tid) (base + 6 + 2 * s.rowVars)).getRoot := by
  obtain ⟨hcols, hroot⟩ := zkdxColLater_res hL cs tk nttLog ⟨s, next⟩ tid data batch coins H v base
  refine ⟨?_, ?_⟩
  · rw [hcols]
    have hop := zkdxCols_openAt data
      (fun p => zkdxCol s s.maskWords (merkleLevelsToArrays (levelsOfV vD (jTreeDepth tidD) bD)) saltD p
        (towerRowsMatrix s.rows s.width data.source.data) (towerRowsMatrix s.rows s.pads data.source.pads)
        (zkdxRead (n := s.maskWords) (data.source.u.take s.maskWords))
        (zkdxRead (n := s.pads) (data.source.u.drop s.maskWords)))
      (zkdxPktIdx ⟨s, next⟩ tid v base) (fun p hp => by
        rw [hod]
        exact zkdxCol_open hL cs tidD s s.maskWords data.source saltD HD vD bD hdD hok hu p
          (decodeChIdx_lt s.codeLog s.checks _ p hp))
    rw [hop, Option.getD_some, zkdxCol_later_idx a ⟨s, next⟩ tid v base hc hk]
    exact zkdxCols_ofFn _ _ _ _ _ _ _ _ _
  · rw [hroot, ZkSDXBase2.zkdx_later_oracle]
    exact (zkdxCol_meta hL cs tid _ _ _ _ H v _).2.1

/-! ## 2. Two-rung cores over an abstract first output -/

/-- The joint tower's two ORIGINAL later rungs' columns and next roots, over an abstract first
output `c1` (valid at W2, U at the tail coins, oracle the original W2 commitment of its own
source), any batch `b2` and the tail coins `coins = idealTowerCoins orig fill1 (astJointTail jd) z`. -/
theorem zkdxColJointLaterCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (jd : JointTowerDraws) (z : (astJointTail jd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astJointTail jd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jJointW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astJointTail jd) z))
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (b1 : ℕ)
    (hod : c1.oracle = (commitTowerTreeFixedProg L hL cs (.inr .jointW2) jJointW2Shp jJointW2Shp.maskWords
      c1.source coins.firstSwitch.salts).res H1 v1 b1)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : jd.w2 = ZkSDRead.laterAt ZK60.J.w2 jJointW2Shp (.inr .jointW3) u base2)
    (hw3 : jd.w3 = ZkSDRead.laterAt ZK60.J.w3 jJointW3Shp (.inr .jointW4) u
      (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3))) :
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res H u base2
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res H u base3
    r2.1.cols = zkdxCols jJointW2Shp jJointW2Shp.maskWords
        (merkleLevelsToArrays (levelsOfV v1 (jTreeDepth (.inr .jointW2)) b1)) coins.firstSwitch.salts
        (fun t : Fin ZK60.J.w2.checks => (jd.w2.s t).val)
        (towerRowsMatrix jJointW2Shp.rows jJointW2Shp.width c1.source.data)
        (towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads c1.source.pads)
        (zkdxRead (n := jJointW2Shp.maskWords) (c1.source.u.take jJointW2Shp.maskWords))
        (zkdxRead (n := jJointW2Shp.pads) (c1.source.u.drop jJointW2Shp.maskWords)) ∧
      r2.1.nextRoot = (levelsOfV u (jTreeDepth (.inr .jointW3)) (base2 + 6 + 2 * jJointW2Shp.rowVars)).getRoot ∧
      r3.1.cols = zkdxCols jJointW3Shp jJointW3Shp.maskWords
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr .jointW3)) (base2 + 6 + 2 * jJointW2Shp.rowVars)))
        coins.secondSwitch.salts (fun t : Fin ZK60.J.w3.checks => (jd.w3.s t).val)
        (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.width r2.2.1.source.data)
        (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.pads r2.2.1.source.pads)
        (zkdxRead (n := jJointW3Shp.maskWords) (r2.2.1.source.u.take jJointW3Shp.maskWords))
        (zkdxRead (n := jJointW3Shp.pads) (r2.2.1.source.u.drop jJointW3Shp.maskWords)) ∧
      r3.1.nextRoot = (levelsOfV u (jTreeDepth (.inr .jointW4)) (base3 + 6 + 2 * jJointW3Shp.rowVars)).getRoot := by
  dsimp only
  have ht := ZkSDXSites.zkdxJointTail hL cs (astJointTail jd) z orig fill1 coins hc (.inr .jointW3) (.inr .jointW4)
    c1 b2 hok hu H u base2
  dsimp only at ht
  obtain ⟨⟨hok3, -⟩, -⟩ := ht
  have h2 := zkdxColLater hL cs .jointOpen 21 jJointW2Shp jJointW3Shp (.inr .jointW3) c1 b2 coins.secondSwitch
    H u base2 (.inr .jointW2) rfl coins.firstSwitch.salts H1 v1 b1 hod hok (fun _ => by decide)
    ZK60.J.w2 (by decide) (by decide)
  have hlo := ZkSDXBase2.zkdx_later_oracle hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
    coins.secondSwitch H u base2
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res H u base2 := ⟨_, rfl⟩
  rw [← hr2] at hlo hok3 h2 ⊢
  have h3 := zkdxColLater hL cs .jointOpen 21 jJointW3Shp jJointW4Shp (.inr .jointW4) r2.2.1 r2.2.2 coins.thirdSwitch
    H u (base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)) (.inr .jointW3) rfl
    coins.secondSwitch.salts H u (base2 + 6 + 2 * jJointW2Shp.rowVars) hlo hok3 (fun _ => by decide) ZK60.J.w3
    (by decide) (by decide)
  rw [hw2, hw3]
  exact ⟨h2.1, h2.2, h3.1, h3.2⟩

/-- Every block tower's two ORIGINAL later rungs' columns and next roots, over an abstract first
output `c1` (any `k`). -/
theorem zkdxColBlockLaterCore {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bd : BlkTowerDraws) (z : (astBlkTail bd).Coins) (orig : TowerCoins) {fl1 : ℕ}
    (fill1 : Fin fl1 → shdP_K) (coins : TowerCoins) (hc : coins = idealTowerCoins orig fill1 (astBlkTail bd) z)
    (c1 : Committed) (b2 : Batch) (hok : sourceRowsOk jBlockW2Shp c1.source = true)
    (hu : c1.source.u = towerCoinsU (headLaterCoins (astBlkTail bd) z))
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (b1 : ℕ)
    (hod : c1.oracle = (commitTowerTreeFixedProg L hL cs (.inr (.blkW2 k)) jBlockW2Shp jBlockW2Shp.maskWords
      c1.source coins.firstSwitch.salts).res H1 v1 b1)
    (H : QB L → Dig) (u : ℕ → Dig) (base2 : ℕ)
    (hw2 : bd.w2 = ZkSDRead.laterAt w2V2 jBlockW2Shp (.inr (.blkW3 k)) u base2)
    (hw3 : bd.w3 = ZkSDRead.laterAt w3V2 jBlockW3Shp (.inr (.blkW4 k)) u
      (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)))) :
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res H u base2
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res H u base3
    r2.1.cols = zkdxCols jBlockW2Shp jBlockW2Shp.maskWords
        (merkleLevelsToArrays (levelsOfV v1 (jTreeDepth (.inr (.blkW2 k))) b1)) coins.firstSwitch.salts
        (fun t : Fin w2V2.checks => (bd.w2.s t).val)
        (towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.width c1.source.data)
        (towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads c1.source.pads)
        (zkdxRead (n := jBlockW2Shp.maskWords) (c1.source.u.take jBlockW2Shp.maskWords))
        (zkdxRead (n := jBlockW2Shp.pads) (c1.source.u.drop jBlockW2Shp.maskWords)) ∧
      r2.1.nextRoot = (levelsOfV u (jTreeDepth (.inr (.blkW3 k))) (base2 + 6 + 2 * jBlockW2Shp.rowVars)).getRoot ∧
      r3.1.cols = zkdxCols jBlockW3Shp jBlockW3Shp.maskWords
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkW3 k))) (base2 + 6 + 2 * jBlockW2Shp.rowVars)))
        coins.secondSwitch.salts (fun t : Fin w3V2.checks => (bd.w3.s t).val)
        (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.width r2.2.1.source.data)
        (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.pads r2.2.1.source.pads)
        (zkdxRead (n := jBlockW3Shp.maskWords) (r2.2.1.source.u.take jBlockW3Shp.maskWords))
        (zkdxRead (n := jBlockW3Shp.pads) (r2.2.1.source.u.drop jBlockW3Shp.maskWords)) ∧
      r3.1.nextRoot = (levelsOfV u (jTreeDepth (.inr (.blkW4 k))) (base3 + 6 + 2 * jBlockW3Shp.rowVars)).getRoot := by
  dsimp only
  have ht := ZkSDXSites.zkdxBlockTail hL cs (astBlkTail bd) z orig fill1 coins hc (.inr (.blkW3 k))
    (.inr (.blkW4 k)) c1 b2 hok hu H u base2
  dsimp only at ht
  obtain ⟨⟨hok3, -⟩, -⟩ := ht
  have h2 := zkdxColLater hL cs .blkOpen 21 jBlockW2Shp jBlockW3Shp (.inr (.blkW3 k)) c1 b2 coins.secondSwitch
    H u base2 (.inr (.blkW2 k)) rfl coins.firstSwitch.salts H1 v1 b1 hod hok (fun _ => by decide)
    w2V2 (by decide) (by decide)
  have hlo := ZkSDXBase2.zkdx_later_oracle hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
    coins.secondSwitch H u base2
  obtain ⟨r2, hr2⟩ : ∃ r2, r2 = (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res H u base2 := ⟨_, rfl⟩
  rw [← hr2] at hlo hok3 h2 ⊢
  have h3 := zkdxColLater hL cs .blkOpen 21 jBlockW3Shp jBlockW4Shp (.inr (.blkW4 k)) r2.2.1 r2.2.2 coins.thirdSwitch
    H u (base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))) (.inr (.blkW3 k)) rfl
    coins.secondSwitch.salts H u (base2 + 6 + 2 * jBlockW2Shp.rowVars) hlo hok3 (fun _ => by decide) w3V2
    (by decide) (by decide)
  rw [hw2, hw3]
  exact ⟨h2.1, h2.2, h3.1, h3.2⟩

end Generic

/-! ## 3. The deployed sites -/

section Sites

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig)

/-- **The joint tower's TWO ORIGINAL later column lists and next roots at the deployed run**, at
the SAME `r1`, `c1`, `b2`, `r2`, `r3` as `ZkSDXPkt3.zkdx_joint_packets` (ANY source oracle
metadata, coefficients, preprocessing values and answer data for the first stage; ANY `b2`).
`r2`'s columns restore from `c1`'s native readings, the original W2 tree at
`base1 + 2 src.rowVars` and the `firstSwitch` salts; `r3`'s from `r2.2.1`'s, the original W3 tree
at `base2 + 6 + 2 W2.rowVars` and the `secondSwitch` salts; positions are the CURRENT `jd.w2` /
`jd.w3` reader positions. No caller premise. -/
theorem zkdx_joint_later_cols (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (od : OracleData) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch) :
    let jd := (towSideAt B hdom hsh hx0).jdOf W v
    let u := extend (vJ B W v)
    let coins := (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch
    let source : Committed := ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩
    let r1 := (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo source coeff
      (source.source.u.take jJointSrcShp.maskWords) target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.jointSuffixPos ZkSDRead.jointBase
    let r2 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) c1 b2
      coins.secondSwitch).res (fun _ => zeroDig) u base2
    let base3 := base2 + laterRungLen ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3)
    let r3 := (laterRungFixedProg L hL cs .jointOpen 21 ⟨jJointW3Shp, jJointW4Shp⟩ (.inr .jointW4)
      r2.2.1 r2.2.2 coins.thirdSwitch).res (fun _ => zeroDig) u base3
    r2.1.cols = zkdxCols jJointW2Shp jJointW2Shp.maskWords
        (merkleLevelsToArrays (levelsOfV v1 (jTreeDepth (.inr .jointW2))
          (base1 + 2 * OutWire.shield3bOutJointGeo.src.rowVars))) coins.firstSwitch.salts
        (fun t : Fin ZK60.J.w2.checks => (jd.w2.s t).val)
        (towerRowsMatrix jJointW2Shp.rows jJointW2Shp.width r1.2.1.data)
        (towerRowsMatrix jJointW2Shp.rows jJointW2Shp.pads r1.2.1.pads)
        (zkdxRead (n := jJointW2Shp.maskWords) (r1.2.1.u.take jJointW2Shp.maskWords))
        (zkdxRead (n := jJointW2Shp.pads) (r1.2.1.u.drop jJointW2Shp.maskWords)) ∧
      r2.1.nextRoot = (levelsOfV u (jTreeDepth (.inr .jointW3)) (base2 + 6 + 2 * jJointW2Shp.rowVars)).getRoot ∧
      r3.1.cols = zkdxCols jJointW3Shp jJointW3Shp.maskWords
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr .jointW3)) (base2 + 6 + 2 * jJointW2Shp.rowVars)))
        coins.secondSwitch.salts (fun t : Fin ZK60.J.w3.checks => (jd.w3.s t).val)
        (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.width r2.2.1.source.data)
        (towerRowsMatrix jJointW3Shp.rows jJointW3Shp.pads r2.2.1.source.pads)
        (zkdxRead (n := jJointW3Shp.maskWords) (r2.2.1.source.u.take jJointW3Shp.maskWords))
        (zkdxRead (n := jJointW3Shp.pads) (r2.2.1.source.u.drop jJointW3Shp.maskWords)) ∧
      r3.1.nextRoot = (levelsOfV u (jTreeDepth (.inr .jointW4)) (base3 + 6 + 2 * jJointW3Shp.rowVars)).getRoot := by
  dsimp only
  have hh := ZkSDXPkt3.zkdxPkt_joint_head B hdom hsh hx0 W v x cs (.inr .jointW2) od coeff target sum eps tr
    H1 v1 base1
  dsimp only at hh
  have hc := congrArg Prod.snd (SolB1DTowerCoins.towerCoins_joint_installed B hdom hsh hx0 W v x cs)
  dsimp only at hc
  have hod := ZkSDXPkt3.zkdxPkt_joint_oracle hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
    ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩ coeff
    ((towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take jJointSrcShp.maskWords) target sum eps tr
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch H1 v1 base1
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
      ⟨towerArrayJoint hR hW hIn hOut cfg dBase x cs, od⟩ coeff
      ((towerArrayJoint hR hW hIn hOut cfg dBase x cs).u.take jJointSrcShp.maskWords) target sum eps tr
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch).res H1 v1 base1 := ⟨_, rfl⟩
  rw [← hr1] at hh hod ⊢
  exact zkdxColJointLaterCore hL cs ((towSideAt B hdom hsh hx0).jdOf W v)
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2 (jInstallTowerSalts dBase cs.2).joint.switch
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.2 _ hc ⟨r1.2.1, r1.2.2⟩ b2 hh.1 hh.2.1 H1 v1
    (base1 + 2 * OutWire.shield3bOutJointGeo.src.rowVars) hod
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointSuffixPos ZkSDRead.jointBase)
    (ZkSDXPkt3.zkdxPkt_jd_w2 B hdom hsh hx0 W v) (ZkSDXPkt3.zkdxPkt_jd_w3 B hdom hsh hx0 W v)

/-- **Every block tower's TWO ORIGINAL later column lists and next roots at the deployed run**,
for ALL 26 blocks `k` and ANY H draw `bga`, at the SAME `r1`, `c1`, `b2`, `r2`, `r3` as
`ZkSDXPkt3.zkdx_block_packets`. No caller premise. -/
theorem zkdx_block_later_cols (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (bga : Fp2 × Fp2 × Fp2) (coeff : List Fp2) (target sum eps : Fp2) (tr : Tr)
    (H1 : QB L → Dig) (v1 : ℕ → Dig) (base1 : ℕ) (b2 : Batch) :
    let bd := (towSideAt B hdom hsh hx0).bdOf W v k
    let u := extend (vJ B W v)
    let coins := ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower
    let r1 := (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp
      (towerArrayBlock hR hW hIn hOut cfg dBase x cs k bga) coeff target sum eps tr coins).res H1 v1 base1
    let c1 : Committed := ⟨r1.2.1, r1.2.2⟩
    let base2 := ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)
    let r2 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k)) c1 b2
      coins.secondSwitch).res (fun _ => zeroDig) u base2
    let base3 := base2 + laterRungLen ⟨jBlockW2Shp, jBlockW3Shp⟩ (.inr (.blkW3 k))
    let r3 := (laterRungFixedProg L hL cs .blkOpen 21 ⟨jBlockW3Shp, jBlockW4Shp⟩ (.inr (.blkW4 k))
      r2.2.1 r2.2.2 coins.thirdSwitch).res (fun _ => zeroDig) u base3
    r2.1.cols = zkdxCols jBlockW2Shp jBlockW2Shp.maskWords
        (merkleLevelsToArrays (levelsOfV v1 (jTreeDepth (.inr (.blkW2 k))) (base1 + 2 * jBlockSrcShp.rowVars)))
        coins.firstSwitch.salts (fun t : Fin w2V2.checks => (bd.w2.s t).val)
        (towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.width r1.2.1.data)
        (towerRowsMatrix jBlockW2Shp.rows jBlockW2Shp.pads r1.2.1.pads)
        (zkdxRead (n := jBlockW2Shp.maskWords) (r1.2.1.u.take jBlockW2Shp.maskWords))
        (zkdxRead (n := jBlockW2Shp.pads) (r1.2.1.u.drop jBlockW2Shp.maskWords)) ∧
      r2.1.nextRoot = (levelsOfV u (jTreeDepth (.inr (.blkW3 k))) (base2 + 6 + 2 * jBlockW2Shp.rowVars)).getRoot ∧
      r3.1.cols = zkdxCols jBlockW3Shp jBlockW3Shp.maskWords
        (merkleLevelsToArrays (levelsOfV u (jTreeDepth (.inr (.blkW3 k))) (base2 + 6 + 2 * jBlockW2Shp.rowVars)))
        coins.secondSwitch.salts (fun t : Fin w3V2.checks => (bd.w3.s t).val)
        (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.width r2.2.1.source.data)
        (towerRowsMatrix jBlockW3Shp.rows jBlockW3Shp.pads r2.2.1.source.pads)
        (zkdxRead (n := jBlockW3Shp.maskWords) (r2.2.1.source.u.take jBlockW3Shp.maskWords))
        (zkdxRead (n := jBlockW3Shp.pads) (r2.2.1.source.u.drop jBlockW3Shp.maskWords)) ∧
      r3.1.nextRoot = (levelsOfV u (jTreeDepth (.inr (.blkW4 k))) (base3 + 6 + 2 * jBlockW3Shp.rowVars)).getRoot := by
  dsimp only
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
  rw [← hr1] at hh hod ⊢
  exact zkdxColBlockLaterCore hL cs k ((towSideAt B hdom hsh hx0).bdOf W v k)
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2 ((jInstallTowerSalts dBase cs.2).compact k).tower
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.2 _ hc ⟨r1.2.1, r1.2.2⟩ b2 hh.1 hh.2.1 H1 v1
    (base1 + 2 * jBlockSrcShp.rowVars) hod
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k))
    (ZkSDXPkt3.zkdxPkt_bd_w2 B hdom hsh hx0 W v k) (ZkSDXPkt3.zkdxPkt_bd_w3 B hdom hsh hx0 W v k)

end Sites

/-! ## Non-vacuity -/

/-- Fixture: the later-rung position reader at a REAL installed rung (joint W2 -> W3, all-zero
answers, base `b`) is the CURRENT `laterAt` reader's position list. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises b := b = ZkSDRead.jointSuffixPos ZkSDRead.jointBase
  honestAccepts b := zkdxPktIdx ⟨jJointW2Shp, jJointW3Shp⟩ (.inr .jointW3) (fun _ => zeroDig) b =
    List.ofFn (fun t : Fin ZK60.J.w2.checks =>
      ((ZkSDRead.laterAt ZK60.J.w2 jJointW2Shp (.inr .jointW3) (fun _ => zeroDig) b).s t).val)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, zkdxCol_later_idx _ _ _ _ _ (by decide) (by decide)⟩

/-- Failure control: the reader identity needs the rung's check count; the joint BASE-side W3
rung has a different domain from W2, so the W2 positions are not read on the W3 code. -/
theorem nonVacuity_discriminates : jJointW2Shp.codeLog ≠ jJointW3Shp.codeLog ∨ jJointW2Shp.rows ≠ jJointW3Shp.rows := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDXCol3
