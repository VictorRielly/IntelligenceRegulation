/-
Complete CURRENT tower records and original wire bytes.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DBasePacket
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDXLC2

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DWholeTower
open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.HonestShield ZK60.ZKHonest
open ZK60.Lib.SegmentRun.JHonest
open ProverTower (Committed TowerCoins encodeJointTower)
open ProverCommit (SwitchCoins OracleData)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungFixedProg treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes (foldRoundsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape (commitTowerTreeFixedProg_ptLen chIdxFixedProg_ptLen drawsFixedProg_ptLen)
open private trAbsOpsFixedProg_pad_ptLen from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerShape
open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket (firstPacketJointParts firstPacketBlockParts)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Both root projections of the SAME original later rung refer to its own committed output. -/
theorem whole_later_root_pair {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H u base).1.nextRoot =
      ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H u base).2.1.oracle.root := by
  unfold laterRungFixedProg
  rw [PProg.res_andThen H u _ _ 5 base (trAbsOpsFixedProg_ptLen L hL tk _ _ _)]
  rw [PProg.res_andThen H u _ _ 1 (base+5) (trChallengeFp2Keyed_ptLen L (by omega) tk.key _)]
  rw [show base+5+1=base+6 by omega]
  rw [PProg.res_andThen H u _ _ (2*T.src.rowVars) (base+6) (foldRoundsFixedProg_ptLen L hL tk _ _ _ _ _)]
  rw [PProg.res_andThen H u _ _ (treePtLen tid) _ (commitTowerTreeFixedProg_ptLen L hL cs tid _ _ _ _)]
  rw [PProg.res_andThen H u _ _ 1 _ (trAbsorbKeyed_ptLen L hL tk.key _ _ _ _)]
  rw [PProg.res_andThen H u _ _ ((T.src.checks+3)/4) _ (chIdxFixedProg_ptLen L (by omega) tk _ _ _)]
  rw [PProg.res_andThen H u _ _ (1+2*T.src.checks) _ (trAbsOpsFixedProg_pad_ptLen hL tk (1+2*T.src.checks) _ _ _)]
  rw [PProg.res_andThen H u _ _ (2+2*T.src.checks) _ (drawsFixedProg_ptLen L hL tk _ _ _ _ _ _)]
  rfl

/-- The original emitted later root is the original public fixed-answer tree root. -/
theorem whole_later_root {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tid : JTreeId) (data : Committed)
    (batch : Batch) (coins : SwitchCoins) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ((laterRungFixedProg L hL cs tk nttLog T tid data batch coins).res H u base).1.nextRoot =
      (levelsOfV u (jTreeDepth tid) (base+6+2*T.src.rowVars)).getRoot := by
  rw [whole_later_root_pair,ZkSDXBase2.zkdx_later_oracle]
  exact (ZkSDXCol1.zkdxCol_meta hL cs tid _ _ _ _ H u _).2.1

/-- Original native metadata and the two original FoldP projections, before source instantiation. -/
noncomputable def wholeJointFoldAt {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (f2 f3 : FoldP) : Prop :=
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
  tail.1.second.fold = f2 ∧ tail.1.third.fold = f3

/-- Original native metadata and the two original FoldP projections, before source instantiation. -/
noncomputable def wholeBlockFoldAt {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (f2 f3 : FoldP) : Prop :=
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
  tail.1.second.fold = f2 ∧ tail.1.third.fold = f3

/-- The original joint parts store EXACTLY those two native folds. -/
theorem whole_joint_parts_folds {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (f2 f3 : FoldP) :
    wholeJointFoldAt hL cs source claims outer coins H u base f2 f3 ↔
      (firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        source claims outer coins H u base).tail.1.second.fold = f2 ∧
      (firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
        source claims outer coins H u base).tail.1.third.fold = f3 := by
  unfold wholeJointFoldAt firstPacketJointParts
  dsimp only
  rw [ZkSDXEnd1.zkdxEnd_joint_pos]

/-- The original compact parts store EXACTLY the SAME two native folds. -/
theorem whole_block_parts_folds {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (f2 f3 : FoldP) :
    wholeBlockFoldAt hL cs k a h claims outer coins H u base f2 f3 ↔
      (firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        a h claims outer coins H u base).tail.1.second.fold = f2 ∧
      (firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
        a h claims outer coins H u base).tail.1.third.fold = f3 := by
  unfold wholeBlockFoldAt firstPacketBlockParts
  dsimp only
  rw [ZkSDXEnd1.zkdxEnd_block_pos]


open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointW2Shp jBlockW2Shp)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
  (jJointW3Shp jJointW4Shp jBlockW3Shp jBlockW4Shp)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (laterRungLen)

/-- Native joint parts' later roots depend only on the original public answer positions. -/
theorem whole_joint_parts_roots {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let p := firstPacketJointParts hL cs (.inr .jointW2) (.inr .jointW3) (.inr .jointW4) (.inr .jointBaseMask)
      source claims outer coins H u base
    p.tail.1.second.nextRoot = (levelsOfV u (jTreeDepth (.inr .jointW3))
      (ZkSDRead.jointSuffixPos base+6+2*jJointW2Shp.rowVars)).getRoot ∧
    p.tail.1.third.nextRoot = (levelsOfV u (jTreeDepth (.inr .jointW4))
      (ZkSDRead.jointSuffixPos base+laterRungLen ⟨jJointW2Shp,jJointW3Shp⟩ (.inr .jointW3)+6+2*jJointW3Shp.rowVars)).getRoot := by
  unfold firstPacketJointParts
  dsimp only
  rw [ZkSDXEnd1.zkdxEnd_joint_pos,ZkSDXLC1.lc_end_second_joint,ZkSDXLC1.lc_end_third_joint]
  rw [whole_later_root,whole_later_root]
  exact ⟨rfl,rfl⟩

/-- Native compact parts' roots use the corresponding SAME public W3/W4 positions. -/
theorem whole_block_parts_roots {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    let p := firstPacketBlockParts hL cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
      a h claims outer coins H u base
    p.tail.1.second.nextRoot = (levelsOfV u (jTreeDepth (.inr (.blkW3 k)))
      (ZkSDRead.blkSuffixPos k base+6+2*jBlockW2Shp.rowVars)).getRoot ∧
    p.tail.1.third.nextRoot = (levelsOfV u (jTreeDepth (.inr (.blkW4 k)))
      (ZkSDRead.blkSuffixPos k base+laterRungLen ⟨jBlockW2Shp,jBlockW3Shp⟩ (.inr (.blkW3 k))+6+2*jBlockW3Shp.rowVars)).getRoot := by
  unfold firstPacketBlockParts
  dsimp only
  rw [ZkSDXEnd1.zkdxEnd_block_pos,ZkSDXLC2.lc_end_second_block,ZkSDXLC2.lc_end_third_block]
  rw [whole_later_root,whole_later_root]
  exact ⟨rfl,rfl⟩

/-- The complete original LaterP record is fixed by its three original fields. -/
theorem whole_later_fields (p : LaterP) (root : Dig) (fold : FoldP) (cols : List Opened)
    (hr : p.nextRoot=root) (hf : p.fold=fold) (hc : p.cols=cols) : p=⟨root,fold,cols⟩ := by
  cases p
  cases hr
  cases hf
  cases hc
  rfl


/-- Equality of all three fields is equality of the original complete packet. -/
theorem whole_later_ext (p q : LaterP) (hr : p.nextRoot=q.nextRoot)
    (hf : p.fold=q.fold) (hc : p.cols=q.cols) : p=q := by
  exact (whole_later_fields p q.nextRoot q.fold q.cols hr hf hc).trans (by cases q; rfl)

/-- Complete byte reconstruction on plain original joint program DATA. -/
theorem whole_joint_combine {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (source : Committed) (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (c : BaseCoins shdP_K jJointW4Shp.width jJointW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (first second third : LaterP) (b : BaseP)
    (hb : SolB1DBasePacket.basePacketJointNative hL cs source claims outer coins H u base first b)
    (hf : wholeJointFoldAt hL cs source claims outer coins H u base second.fold third.fold)
    (hc : ZkSDXLC1.lcJointAt hL cs source claims outer coins c H u base second.cols third.cols)
    (hr : second.nextRoot = (levelsOfV u (jTreeDepth (.inr .jointW3))
      (ZkSDRead.jointSuffixPos base+6+2*jJointW2Shp.rowVars)).getRoot ∧
      third.nextRoot = (levelsOfV u (jTreeDepth (.inr .jointW4))
      (ZkSDRead.jointSuffixPos base+laterRungLen ⟨jJointW2Shp,jJointW3Shp⟩ (.inr .jointW3)+6+2*jJointW3Shp.rowVars)).getRoot) :
    ((B1TowerJnt.jointTowerFixedProg L hL cs source claims outer coins).res H u base).1 =
      encodeJointTower first ⟨second,third,b⟩ := by
  have hR := whole_joint_parts_roots hL cs source claims outer coins H u base
  have hF := (whole_joint_parts_folds hL cs source claims outer coins H u base second.fold third.fold).mp hf
  have hC := ZkSDXLC2.lc_parts_joint_at hL cs source claims outer coins c H u base second.cols third.cols hc
  have h2 := whole_later_ext _ second (hR.1.trans hr.1.symm) hF.1 hC.1
  have h3 := whole_later_ext _ third (hR.2.trans hr.2.symm) hF.2 hC.2
  have hw := congrArg Prod.fst hb.2.2
  refine hw.trans ?_
  unfold SolB1DBasePacket.basePacketJointFinish SolB1DTowerBytes.towerBytesJointFinish
    SolB1DBasePacket.basePacketTail
  dsimp only
  rw [h2,h3]

/-- Complete byte reconstruction on the original compact encoder, including its first packet rule. -/
theorem whole_block_combine {L : ℕ} (hL : 2^20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin ZK60.J.blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (c : BaseCoins shdP_K jBlockW4Shp.width jBlockW4Shp.pads)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (first : FirstRungP) (second third : LaterP) (b : BaseP)
    (hb : SolB1DBasePacket.basePacketBlockNative hL cs k a h claims outer coins H u base first b)
    (hf : wholeBlockFoldAt hL cs k a h claims outer coins H u base second.fold third.fold)
    (hc : ZkSDXLC2.lcBlockAt hL cs k a h claims outer coins c H u base second.cols third.cols)
    (hr : second.nextRoot = (levelsOfV u (jTreeDepth (.inr (.blkW3 k)))
      (ZkSDRead.blkSuffixPos k base+6+2*jBlockW2Shp.rowVars)).getRoot ∧
      third.nextRoot = (levelsOfV u (jTreeDepth (.inr (.blkW4 k)))
      (ZkSDRead.blkSuffixPos k base+laterRungLen ⟨jBlockW2Shp,jBlockW3Shp⟩ (.inr (.blkW3 k))+6+2*jBlockW3Shp.rowVars)).getRoot) :
    ((B1TowerBlk.blockTowerFixedProg L hL cs k a h claims outer coins).res H u base).1 =
      SolB1DTowerBytes.towerBytesBlockPack (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
        first ⟨second,third,b⟩ := by
  have hR := whole_block_parts_roots hL cs k a h claims outer coins H u base
  have hF := (whole_block_parts_folds hL cs k a h claims outer coins H u base second.fold third.fold).mp hf
  have hC := ZkSDXLC2.lc_parts_block_at hL cs k a h claims outer coins c H u base second.cols third.cols hc
  have h2 := whole_later_ext _ second (hR.1.trans hr.1.symm) hF.1 hC.1
  have h3 := whole_later_ext _ third (hR.2.trans hr.2.symm) hF.2 hC.2
  have hw := congrArg Prod.fst hb.2.2
  refine hw.trans ?_
  unfold SolB1DBasePacket.basePacketBlockFinish SolB1DTowerBytes.towerBytesBlockFinish
    SolB1DBasePacket.basePacketTail
  dsimp only
  rw [h2,h3]

open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (goodAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerArrays (towerArrayJoint towerArrayBlock)

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig) (vd : ℕ)
  (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (OracleData)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jJointSrcShp)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (merkleLevelsToArrays)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jTreeDepth)

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstPacket
  (firstPacketJoint firstPacketBlock firstPacketBlockCurrentCore)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge (tailBaseCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (ClaimsSourceData claimsRetainedSource)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkLen blkSrcA blkSrcH)

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFirstFold (firstFoldOfView)

/-- Both original joint later folds at the EXISTING CURRENT second/third view fields. -/
noncomputable def wholeJointFoldsCurrent (e : Ends) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  wholeJointFoldAt hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch
    (fun _ => zeroDig) u ZkSDRead.jointBase
    (firstFoldOfView x1.2.1.2.2.2.2.1) (firstFoldOfView x1.2.1.2.2.2.2.2.1)

include ha in
/-- The actual accepted joint source supplies both CURRENT folds at its OWN original metadata. -/
theorem whole_joint_folds (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    wholeJointFoldsCurrent B hdom hsh hx0 hPins W v vd y cs e := by
  have hp := fun target sum trial => SolB1DPacketsAt.packetsAt_joint_at B hdom hsh hx0 hPins W v vd ha y cs e he target sum trial
  have hV := SolB1DFirstCarry.firstCarry_joint_view
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y (proofCoins B hdom hsh hx0 W v cs)
  unfold SolB1DPacketsAt.packetsAtJointOk at hp
  unfold wholeJointFoldsCurrent wholeJointFoldAt
  dsimp only at hp ⊢
  generalize heo : SolB1DStageCuts.outEndAt hL cs (incCfg cfg vd)
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs) e.stages.block.1
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) (extend (vJ B W v))
    B1ShapeIndep.jOutOpenBase = eo at hp ⊢
  generalize hws : (B1TowerJnt.jointTowerBindProg L hL e.stages.block.1.owner.sourceSeal.source.oracle.root
    eo.claims eo.mah.2).res (fun _ => zeroDig) (extend (vJ B W v)) ZkSDRead.jointBase = ws at hp ⊢
  have hu := SolB1DFirstPacket.firstPacket_joint_u OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source eo.claims ws.1
  generalize hprep : jntPrepTuple OutWire.shield3bOutJointGeo e.stages.block.1.owner.sourceSeal.source eo.claims ws.1 = prep at hp hu ⊢
  rw [hu] at hp ⊢
  have hp1 := hp prep.1.1 prep.2.2.2 ws.2
  unfold SolB1DPacketsAt.packetsAtJointNativeOk at hp1
  dsimp only at hp1
  simp only [ZkSDRead.jointFirstFold,ZkSDRead.gJ,Nat.add_assoc] at hp1
  generalize hep : (B1TowerJnt.jointTowerPrepProg L hL OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source.oracle.root ws.2 prep.1.1 prep.2.2.2).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+ZK60.J.sites)) = ep at hp1 ⊢
  rw [ZkSDXLC1.lc_end_second_joint,ZkSDXLC1.lc_end_third_joint]
  simp only [Nat.add_assoc]
  generalize hfw : (B1TowerJnt.jointTowerFoldW2Prog L hL cs (.inr .jointW2) OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source prep.2.1
    (e.stages.block.1.owner.sourceSeal.source.source.u.take OutWire.shield3bOutJointGeo.src.maskWords)
    prep.1.1 prep.2.2.2 ep.1 ep.2
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).joint.switch).res (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+(ZK60.J.sites+10))) = fw at hp1 ⊢
  generalize hidx : (B1TowerJnt.jointTowerIdxDrawProg L hL OutWire.shield3bOutJointGeo
    e.stages.block.1.owner.sourceSeal.source fw.1.2 fw.2.2).res (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.jointBase+(B1TowerJnt.jointOuterAbsLen+(ZK60.J.sites+(10+
      (2*OutWire.shield3bOutJointGeo.src.rowVars+treePtLen (.inr .jointW2)))))) = idx at hp1 ⊢
  obtain ⟨-, -, h2, h3⟩ := hp1
  rw [h2,h3,hV]
  exact ⟨rfl,rfl⟩



open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (jBlockSrcShp)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At)

/-- Two CURRENT compact folds over plain prefix DATA. -/
noncomputable def wholeBlockFoldsData (k : Fin ZK60.J.blocks) (odA odH : OracleData)
    (bga : Fp2 × Fp2 × Fp2) (data : ClaimsSourceData) (outer : Tr) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let x1 := ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs
  wholeBlockFoldAt hL cs k ⟨blkSrcA (s.middle k),odA⟩ ⟨blkSrcH (s.middle k) bga,odH⟩
    data.1 outer (s.middle k).tower (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)
    (firstFoldOfView (x1.2.2 k).2.2.2.2.1) (firstFoldOfView (x1.2.2 k).2.2.2.2.2.1)

/-- Source uniqueness and universal ORIGINAL metadata specialize the two compact folds. -/
theorem whole_block_folds_data (k : Fin ZK60.J.blocks) (odA odH : OracleData)
    (bga : Fp2 × Fp2 × Fp2) (data : ClaimsSourceData) (outer : Tr)
    (hdraw : bga = ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)
    (hs : claimsRetainedSource B hdom hsh hx0 W v vd
      (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) = some data)
    (hP : ∀ target sum trial, SolB1DPacketsAt.packetsAtBlockOk B hdom hsh hx0 hPins W v vd y cs
      k odA odH outer target sum trial) :
    wholeBlockFoldsData B hdom hsh hx0 hPins W v vd y cs k odA odH bga data outer := by
  have hV := SolB1DFirstCarry.firstCarry_block_view
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd) y (proofCoins B hdom hsh hx0 W v cs) k
  unfold wholeBlockFoldsData wholeBlockFoldAt
  dsimp only [ZkSDXBV1.bvView]
  rw [hdraw]
  have hbd := SolB1DClaimsWeights.claims_weights_bind_draws hL odA.root odH.root (data.1.a.map Prod.snd)
    (data.1.h.map Prod.snd) outer (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)
  rw [hbd]
  generalize hws : (B1TowerBlk.blockTowerBindProg L hL odA.root odH.root (data.1.a.map Prod.snd)
    (data.1.h.map Prod.snd) outer).res (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k) = ws
  generalize hprep : B1TowerBlk.blkPrepTuple (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    (ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21))
    ⟨blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k),odA⟩
    ⟨blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩
    data.1 (ZkSDRead.fpAt (extend (vJ B W v)) (ZkSDRead.blkBatPos (ZkSDRead.blkBase k) 0) B1TowerBlk.blkTowerClaims) = prep
  have hprepS : B1TowerBlk.blkPrepTuple ZkSDRead.gB (ProverBlockTower.unionShape ZkSDRead.gB)
    ⟨blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k),odA⟩
    ⟨blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩
    data.1 (ZkSDRead.fpAt (extend (vJ B W v)) (ZkSDRead.blkBatPos (ZkSDRead.blkBase k) 0) B1TowerBlk.blkTowerClaims) = prep := hprep
  have hP1 := hP prep.2.1.1 prep.2.2.2 ws.2
  unfold SolB1DPacketsAt.packetsAtBlockOk at hP1
  dsimp only at hP1
  obtain ⟨data',hd',hP2⟩ := hP1
  obtain rfl : data = data' := (Option.some.inj (hd'.symm.trans hs)).symm
  rw [SolB1DClaimsWeights.claims_weights_bind_draws hL odA.root odH.root data.2.1 data.2.2 outer
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k)] at hP2
  rw [hprepS] at hP2
  have hk : ZkSDRead.gB.k = jBlockSrcShp.rowVars := by decide +kernel
  have hpos : ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) + 2 * ZkSDRead.gB.k + treePtLen (.inr (.blkW2 k)) =
    ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims) + 17 + (2 * jBlockSrcShp.rowVars + treePtLen (.inr (.blkW2 k))) := by
    rw [hk]
    unfold ZkSDRead.blkFirstFold
    omega
  rw [hpos] at hP2
  rw [show ZkSDRead.blkFirstFold (ZkSDRead.blkBase k) =
    ZkSDRead.blkBase k + (4 + B1TowerBlk.blkTowerClaims) + 17 from rfl] at hP2
  rw [← ZkSDXEnd2.zkdxEnd_union, ← ZkSDXEnd2.zkdxEnd_gB]
  generalize hep : (B1TowerBlk.blockTowerPrepProg L hL ZkSDRead.gB odA.root odH.root ws.2 prep.2.1.1 prep.2.2.2).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k+(4+B1TowerBlk.blkTowerClaims)) = ep at hP2 ⊢
  unfold SolB1DPacketsAt.packetsAtBlockNativeOk at hP2
  dsimp only at hP2
  rw [ZkSDXLC2.lc_end_second_block,ZkSDXLC2.lc_end_third_block]
  simp only [Nat.add_assoc] at hP2 ⊢
  generalize hfw : (B1TowerBlk.blockTowerFoldW2Prog L hL cs (.inr (.blkW2 k)) ZkSDRead.gB jBlockSrcShp
    prep.1 prep.2.2.1 prep.2.1.1 prep.2.2.2 ep.1 ep.2
    ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k).tower).res
    (fun _ => zeroDig) (extend (vJ B W v)) (ZkSDRead.blkBase k+(4+(B1TowerBlk.blkTowerClaims+17))) = fw at hP2 ⊢
  generalize hidx : (B1TowerBlk.blockTowerIdxDrawProg L hL ZkSDRead.gB
    ⟨blkSrcA ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k),odA⟩
    ⟨blkSrcH ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k) (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k),odH⟩
    fw.1.2 fw.2.2).res (fun _ => zeroDig) (extend (vJ B W v))
    (ZkSDRead.blkBase k+(4+(B1TowerBlk.blkTowerClaims+(17+(2*jBlockSrcShp.rowVars+treePtLen (.inr (.blkW2 k))))))) = idx at hP2 ⊢
  obtain ⟨-,-,h2,h3⟩ := hP2
  rw [h2,h3,hV]
  exact ⟨rfl,rfl⟩



/-- CURRENT compact folds at the ACTUAL original A/M/H prefix, with only lower source datum input. -/
noncomputable def wholeBlockFoldsLower (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr) : Prop :=
  let u := extend (vJ B W v)
  let H : QB L → Dig := fun _ => zeroDig
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  let prefixBase := B1RunProg.jBlkBase+jBlkLen*k.val
  let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) C s k before).res H u prefixBase
  let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res H u
    (prefixBase+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  wholeBlockFoldsData B hdom hsh hx0 hPins W v vd y cs k am.2.1 hh.2.1 hh.1 data outer

include ha in
/-- The accepted prefix discharges every native metadata premise of the compact fold helper. -/
theorem whole_block_folds_lower (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e)
    (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed) (data : ClaimsSourceData) (outer : Tr)
    (hs : claimsRetainedSource B hdom hsh hx0 W v vd
      (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) = some data) :
    wholeBlockFoldsLower B hdom hsh hx0 hPins W v vd y cs k before data outer := by
  have hP := fun target sum trial => SolB1DPacketsAt.packetsAt_block_at B hdom hsh hx0 hPins W v vd ha y cs e he
    k before outer target sum trial
  unfold SolB1DPacketsAt.packetsAtBlockPrefixOk at hP
  unfold wholeBlockFoldsLower
  dsimp only [incCfg] at hP ⊢
  exact whole_block_folds_data B hdom hsh hx0 hPins W v vd y cs k _ _ _ data outer
    (hP Fp2.zero Fp2.zero ⟨zeroDig,0,none⟩).1 hs (fun target sum trial => (hP target sum trial).2)



open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofRetainedL1)

/-- Full SECOND joint record from CURRENT view, public W3 root and original W2 salts. -/
noncomputable def wholeJointSecond (x1 : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) : LaterP :=
  ⟨(levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointW3))
    (ZkSDRead.jointSuffixPos ZkSDRead.jointBase+6+2*jJointW2Shp.rowVars)).getRoot,
    firstFoldOfView x1.2.1.2.2.2.2.1,ZkSDXLC1.lcJointSecond B hdom hsh hx0 W v x1 salt⟩

/-- Full THIRD joint record from CURRENT view, public W4 root and original W3 salts. -/
noncomputable def wholeJointThird (x1 : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) : LaterP :=
  ⟨(levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointW4))
    (ZkSDRead.jointSuffixPos ZkSDRead.jointBase+laterRungLen ⟨jJointW2Shp,jJointW3Shp⟩ (.inr .jointW3)+6+2*jJointW3Shp.rowVars)).getRoot,
    firstFoldOfView x1.2.1.2.2.2.2.2.1,ZkSDXLC1.lcJointThird B hdom hsh hx0 W v x1 salt⟩

/-- Full SECOND compact record at k from CURRENT view, public root and original salts. -/
noncomputable def wholeBlockSecond (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (salt : ℕ → Dig) : LaterP :=
  ⟨(levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr (.blkW3 k)))
    (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)+6+2*jBlockW2Shp.rowVars)).getRoot,
    firstFoldOfView (x1.2.2 k).2.2.2.2.1,ZkSDXLC2.lcBlockSecond B hdom hsh hx0 W v x1 k salt⟩

/-- Full THIRD compact record from CURRENT view and the original W4 commitment location. -/
noncomputable def wholeBlockThird (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (salt : ℕ → Dig) : LaterP :=
  ⟨(levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr (.blkW4 k)))
    (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)+laterRungLen ⟨jBlockW2Shp,jBlockW3Shp⟩ (.inr (.blkW3 k))+6+2*jBlockW3Shp.rowVars)).getRoot,
    firstFoldOfView (x1.2.2 k).2.2.2.2.2.1,ZkSDXLC2.lcBlockThird B hdom hsh hx0 W v x1 k salt⟩

/-- Entire ORIGINAL joint byte encoder, with only CURRENT retained fields and original salts. -/
noncomputable def wholeJointGet (x1 : proofRetainedL1 B hdom hsh hx0 W v)
    (saltSrc saltW2 saltW3 saltW4 saltBase : ℕ → Dig) : List UInt8 :=
  encodeJointTower (firstPacketJoint B hdom hsh hx0 W v x1 saltSrc)
    ⟨wholeJointSecond B hdom hsh hx0 W v x1 saltW2,wholeJointThird B hdom hsh hx0 W v x1 saltW3,
      ZkSDXBV1.bvJointGet B hdom hsh hx0 W v x1 saltW4 saltBase⟩

/-- Entire ORIGINAL compact byte encoder with the SAME firstEncodePure/getD behavior. -/
noncomputable def wholeBlockGet (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks)
    (saltA saltH saltW2 saltW3 saltW4 saltBase : ℕ → Dig) : List UInt8 :=
  SolB1DTowerBytes.towerBytesBlockPack (TowerBackend.blockFirstGeometry DeployedV2Keys.jV1OpeningTranscript 21)
    (firstPacketBlock B hdom hsh hx0 W v x1 k saltA saltH)
    ⟨wholeBlockSecond B hdom hsh hx0 W v x1 k saltW2,wholeBlockThird B hdom hsh hx0 W v x1 k saltW3,
      ZkSDXBV2.bvBlockGet B hdom hsh hx0 W v x1 k saltW4 saltBase⟩




/-- The pure joint records use exactly the public roots, before any native source is substituted. -/
theorem whole_joint_get_roots (x1 : proofRetainedL1 B hdom hsh hx0 W v) (s2 s3 : ℕ → Dig) :
    (wholeJointSecond B hdom hsh hx0 W v x1 s2).nextRoot =
      (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointW3))
        (ZkSDRead.jointSuffixPos ZkSDRead.jointBase+6+2*jJointW2Shp.rowVars)).getRoot ∧
    (wholeJointThird B hdom hsh hx0 W v x1 s3).nextRoot =
      (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr .jointW4))
        (ZkSDRead.jointSuffixPos ZkSDRead.jointBase+laterRungLen ⟨jJointW2Shp,jJointW3Shp⟩ (.inr .jointW3)+6+2*jJointW3Shp.rowVars)).getRoot :=
  by
    dsimp only [wholeJointSecond,wholeJointThird]
    exact ⟨Eq.refl _,Eq.refl _⟩

/-- The compact record root projections are fixed at the original block positions. -/
theorem whole_block_get_roots (x1 : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks) (s2 s3 : ℕ → Dig) :
    (wholeBlockSecond B hdom hsh hx0 W v x1 k s2).nextRoot =
      (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr (.blkW3 k)))
        (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)+6+2*jBlockW2Shp.rowVars)).getRoot ∧
    (wholeBlockThird B hdom hsh hx0 W v x1 k s3).nextRoot =
      (levelsOfV (extend (vJ B W v)) (jTreeDepth (.inr (.blkW4 k)))
        (ZkSDRead.blkSuffixPos k (ZkSDRead.blkBase k)+laterRungLen ⟨jBlockW2Shp,jBlockW3Shp⟩ (.inr (.blkW3 k))+6+2*jBlockW3Shp.rowVars)).getRoot :=
  by
    dsimp only [wholeBlockSecond,wholeBlockThird]
    exact ⟨Eq.refl _,Eq.refl _⟩

/-- Entire joint byte output at the SAME original accepted source, claims and outer transcript. -/
noncomputable def wholeJointCurrent (e : Ends) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let before := e.stages.block.1
  let eo := SolB1DStageCuts.outEndAt hL cs (incCfg cfg vd) s before
    e.output.am.1 e.output.slots.1 e.output.am.2.1 e.output.am.2.2.1
    e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2 (fun _ => zeroDig) u B1ShapeIndep.jOutOpenBase
  let x1 := ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs
  ((B1TowerJnt.jointTowerFixedProg L hL cs before.owner.sourceSeal.source eo.claims eo.mah.2 s.joint.switch).res
    (fun _ => zeroDig) u ZkSDRead.jointBase).1 =
    wholeJointGet B hdom hsh hx0 W v x1 s.joint.sourceSalt
      (jInstallTowerSalts dBase cs.2).joint.switch.firstSwitch.salts
      (jInstallTowerSalts dBase cs.2).joint.switch.secondSwitch.salts
      (jInstallTowerSalts dBase cs.2).joint.switch.thirdSwitch.salts
      (jInstallTowerSalts dBase cs.2).joint.switch.base.salts

include ha in
/-- Every original joint byte equals the pure CURRENT-view encoder, with no native continuation input. -/
theorem whole_joint_current (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) :
    wholeJointCurrent B hdom hsh hx0 hPins W v vd y cs e := by
  have hb := SolB1DBasePacket.basePacket_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he
  have hf := whole_joint_folds B hdom hsh hx0 hPins W v vd ha y cs e he
  have hc := ZkSDXLC1.lc_joint B hdom hsh hx0 hPins W v vd ha y cs e he
  unfold SolB1DBasePacket.basePacketJointCurrentAt at hb
  unfold wholeJointFoldsCurrent at hf
  unfold ZkSDXLC1.lcJointOk at hc
  unfold wholeJointCurrent wholeJointGet
  dsimp only [ZkSDXBV1.bvView] at hb hf hc ⊢
  apply whole_joint_combine (c := tailBaseCoins tJ cs.1.1.2.1.2.2.2)
  · exact hb
  · exact hf
  · exact hc
  · exact whole_joint_get_roots B hdom hsh hx0 W v _ _ _

/-- Entire compact bytes at the ACTUAL original A/M/H prefix and source datum. -/
noncomputable def wholeBlockCurrentCore (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (data : ClaimsSourceData) (outer : Tr) : Prop :=
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let u := extend (vJ B W v)
  let base := B1RunProg.jBlkBase+jBlkLen*k.val
  let am := (jBlkCommitAMProg L hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (incCfg cfg vd) s k before).res
    (fun _ => zeroDig) u base
  let hh := (jBlkDrawHProg L hL cs (.inr (.blkH k)) s k am.2.1.root am.2.2.getRoot am.1).res (fun _ => zeroDig) u
    (base+jBlkCommitAMLen (.inr (.blkA k)) (.inl (.segM (blkSeg k))))
  let x1 := ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs
  ((B1TowerBlk.blockTowerFixedProg L hL cs k ⟨blkSrcA (s.middle k),am.2.1⟩ ⟨blkSrcH (s.middle k) hh.1,hh.2.1⟩
    data.1 outer (s.middle k).tower).res (fun _ => zeroDig) u (ZkSDRead.blkBase k)).1 =
    wholeBlockGet B hdom hsh hx0 W v x1 k (s.middle k).aSalt (s.middle k).hSalt
      ((jInstallTowerSalts dBase cs.2).compact k).tower.firstSwitch.salts
      ((jInstallTowerSalts dBase cs.2).compact k).tower.secondSwitch.salts
      ((jInstallTowerSalts dBase cs.2).compact k).tower.thirdSwitch.salts
      ((jInstallTowerSalts dBase cs.2).compact k).tower.base.salts

include ha in
/-- The sole lower source-success input is discharged by the actual pinned consumer below. -/
theorem whole_block_current_core (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e)
    (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed) (data : ClaimsSourceData) (outer : Tr)
    (hs : claimsRetainedSource B hdom hsh hx0 W v vd
      (ZkSDXBV1.bvView B hdom hsh hx0 hPins W v vd y cs) k
      ((d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))) = some data) :
    wholeBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k before data outer := by
  have hb := SolB1DBasePacket.basePacket_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k before data outer hs
  have hf := whole_block_folds_lower B hdom hsh hx0 hPins W v vd ha y cs e he k before data outer hs
  have hc := ZkSDXLC2.lc_block_lower B hdom hsh hx0 hPins W v vd ha y cs e he k before data outer hs
  unfold SolB1DBasePacket.basePacketBlockCurrentCore at hb
  unfold wholeBlockFoldsLower wholeBlockFoldsData at hf
  unfold ZkSDXLC2.lcBlockLowerOk at hc
  unfold wholeBlockCurrentCore wholeBlockGet
  dsimp only [incCfg,ZkSDXBV1.bvView] at hb hf hc ⊢
  apply whole_block_combine (c := tailBaseCoins (tB k) (cs.1.1.2.2 k).2.2.2)
  · exact hb
  · exact hf
  · exact hc
  · exact whole_block_get_roots B hdom hsh hx0 W v _ k _ _


open ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic jBlkBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkBgaU blkB0)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkFixedProg jBlkBodyProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DSourceRun (sourceCustody)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMidCode (middleMaskTree)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsAt (claimsRetainedBlock)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimsPin (ClaimsPinData claimsPinNativeOk claimsPinPrepOk)


/-- SAME complete source/body/frame witness, augmented with the entire CURRENT tower bytes. -/
noncomputable def wholePinned (e : Ends) (k : Fin ZK60.J.blocks) : Prop :=
  let u := extend (vJ B W v)
  let s := dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs
  let C := incCfg cfg vd
  let x1 := ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).view y (proofCoins B hdom hsh hx0 W v cs)
  let x2 := (d2At B hdom hsh hx0 hPins W v vd (blkSeg k)).view y (proofCoins B hdom hsh hx0 W v cs) (cs.1.2 (blkSeg k))
  ∃ (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (q : WireRun.RunState Committed × Frame × Dig) (p : ClaimsPinData) (act : Bool) (t : Tr),
    sourceCustody s.prepared before ∧
    ((jBlkFixedProg L hL cs C (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws).res
      (fun _ => zeroDig) u (jBlkBase+jBlkLen*k.val)).1 = some q ∧
    e.stages.block.2.1[k.val]? = some q.2.1 ∧
    claimsPinNativeOk hL cs (.inr (.blkA k)) (.inl (.segM (blkSeg k))) (.inr (.blkH k)) rfl C
      (LeafRuleRunC.shieldBad (dInstStatic cfg vd)) s k active before ws (fun _ => zeroDig) u
      (jBlkBase+jBlkLen*k.val) p ∧
    (jBlkBodyProg L hL C s k before act (blkBgaU u k) (middleMaskTree u k) t).res (fun _ => zeroDig) u
      (blkB0 k) = (some (p.sps,p.cur),p.mask,p.tr) ∧
    claimsRetainedBlock B hdom hsh hx0 W v vd x1 k x2 = some p.cur.acc.claims ∧
    claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some p.data ∧
    (∀ data,claimsRetainedSource B hdom hsh hx0 W v vd x1 k x2 = some data → data = p.data) ∧
    mapShieldClaims p.cur.acc.claims.a p.cur.acc.claims.h (C.middle k).logupSumClaim = some p.data.1 ∧
    ZkSDBSel.ClRel p.cur.acc.claims (ZkSDBSel.blkClAt (C.middle k) k u (blkBgaU u k) (blkB0 k)) ∧
    (∀ (a h : Committed) (outer : Tr),claimsPinPrepOk B hdom hsh hx0 W v vd x1 k x2 p.data a h outer) ∧
    firstPacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k C before p.data p.tr ∧
    SolB1DBasePacket.basePacketBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k before p.data p.tr ∧
    wholeBlockCurrentCore B hdom hsh hx0 hPins W v vd y cs k before p.data p.tr


include ha in
/-- Original caller source success, transcript, body and frame pins construct the byte theorem internally. -/
theorem whole_pinned (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e) (k : Fin ZK60.J.blocks) :
    wholePinned B hdom hsh hx0 hPins W v vd y cs e k := by
  have hp := SolB1DBasePacket.basePacket_pinned B hdom hsh hx0 hPins W v vd ha y cs e he k
  unfold SolB1DBasePacket.basePacketPinned at hp
  unfold wholePinned
  intro u s C x1 x2
  dsimp only at hp
  obtain ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hbody,hcur,hs,huni,hm,hrel,hprep,hfirst,hbase⟩ := hp
  exact ⟨active,before,ws,q,p,act,t,hsrc,hq,hframe,hpn,hbody,hcur,hs,huni,hm,hrel,hprep,hfirst,hbase,
    whole_block_current_core B hdom hsh hx0 hPins W v vd ha y cs e he k before p.data p.tr hs⟩

/-- One accepted execution, original column/first/BASE facts, and ALL27 original complete byte strings. -/
noncomputable def wholeReady (e : Ends) : Prop :=
  SolB1DBasePacket.basePacketReady B hdom hsh hx0 hPins W v vd y cs e ∧
    ZkSDXLC2.lcReady B hdom hsh hx0 hPins W v vd y cs e ∧
    wholeJointCurrent B hdom hsh hx0 hPins W v vd y cs e ∧
    ∀ k : Fin ZK60.J.blocks,wholePinned B hdom hsh hx0 hPins W v vd y cs e k

include ha in
/-- All native continuation arrays and transcripts disappear from the pure wire-byte getters. -/
theorem whole_ready :
    ∃ e : Ends,EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase (asAdm y) cs
      (fun _ => zeroDig) (extend (vJ B W v)) e ∧ wholeReady B hdom hsh hx0 hPins W v vd y cs e := by
  obtain ⟨e,he,hl⟩ := ZkSDXLC2.lc_ready B hdom hsh hx0 hPins W v vd ha y cs
  have hb : SolB1DBasePacket.basePacketReady B hdom hsh hx0 hPins W v vd y cs e :=
    ⟨hl.1,hl.2.1,SolB1DBasePacket.basePacket_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he,
      SolB1DBasePacket.basePacket_pinned B hdom hsh hx0 hPins W v vd ha y cs e he⟩
  exact ⟨e,he,hb,hl,whole_joint_current B hdom hsh hx0 hPins W v vd ha y cs e he,
    whole_pinned B hdom hsh hx0 hPins W v vd ha y cs e he⟩

/-- Changing one retained SECOND value changes the complete joint LaterP getter. -/
theorem whole_joint_failure2 (x : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) :
    wholeJointSecond B hdom hsh hx0 W v (ZkSDXLC1.lcJointShift2 B hdom hsh hx0 W v x) salt ≠
      wholeJointSecond B hdom hsh hx0 W v x salt := by
  intro h
  exact ZkSDXLC1.lc_joint_failure2 B hdom hsh hx0 W v x salt (congrArg LaterP.cols h)

/-- The same complete-record control applies to the joint THIRD view. -/
theorem whole_joint_failure3 (x : proofRetainedL1 B hdom hsh hx0 W v) (salt : ℕ → Dig) :
    wholeJointThird B hdom hsh hx0 W v (ZkSDXLC1.lcJointShift3 B hdom hsh hx0 W v x) salt ≠
      wholeJointThird B hdom hsh hx0 W v x salt := by
  intro h
  exact ZkSDXLC1.lc_joint_failure3 B hdom hsh hx0 W v x salt (congrArg LaterP.cols h)

/-- The complete compact SECOND getter detects its own single retained value change. -/
theorem whole_block_failure2 (x : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks) (salt : ℕ → Dig) :
    wholeBlockSecond B hdom hsh hx0 W v (ZkSDXLC2.lcBlockShift2 B hdom hsh hx0 W v x k) k salt ≠
      wholeBlockSecond B hdom hsh hx0 W v x k salt := by
  intro h
  exact ZkSDXLC2.lc_block_failure2 B hdom hsh hx0 W v x k salt (congrArg LaterP.cols h)

/-- The complete compact THIRD getter detects its own single retained value change. -/
theorem whole_block_failure3 (x : proofRetainedL1 B hdom hsh hx0 W v) (k : Fin ZK60.J.blocks) (salt : ℕ → Dig) :
    wholeBlockThird B hdom hsh hx0 W v (ZkSDXLC2.lcBlockShift3 B hdom hsh hx0 W v x k) k salt ≠
      wholeBlockThird B hdom hsh hx0 W v x k salt := by
  intro h
  exact ZkSDXLC2.lc_block_failure3 B hdom hsh hx0 W v x k salt (congrArg LaterP.cols h)

open ZK60.Lib.SegmentRun.JHonest.AdmTokSJ
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst (jDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSNVAcc (admX admDom admSh)

/-- REAL deployed accepting sample, universal admitted inputs/full coins, full original bytes.
The control is complete-record getter discrimination; protocol refusal and final Dp NV remain separate. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := JAdmInput admRunS
  premises x := x.1 = admTokS
  honestAccepts x := ∀ (dBase : ShieldSample.Draws) (rJ : JJointFirstRung) (tJ : JJointTailChain)
    (rB : Fin ZK60.J.blocks → JBlkFirstRung) (tB : Fin ZK60.J.blocks → JBlkTailChain)
    (B : BPartA (Hdr:=Unit) (PB:=Dig) (Θ:=Unit) (2^20) le_rfl admRunS admRunS_shieldU1
      admRunS_weightsValid admRunS_inValid admRunS_outValid (jDeployedConfigS admRunS) dBase rJ tJ rB tB)
    (W : Unit),∃ v : Fin (B.FM W).k → Dig,
      goodAt B admDom admSh ⟨x⟩ W v ∧
      (∀ vd (y : AdmissibleFor admRunS vd) (cs : JFullSaltedCoins rJ tJ rB tB),∃ e : Ends,
        EndsOk le_rfl admRunS admRunS_shieldU1 admRunS_weightsValid admRunS_inValid admRunS_outValid
          (jDeployedConfigS admRunS) admDom admSh dBase (asAdm y) cs (fun _ => zeroDig) (extend (vJ B W v)) e ∧
        wholeReady B admDom admSh ⟨x⟩ CompleteSVJ.jConfigPinsS_adm W v vd y cs e) ∧
      ∀ (x1 : proofRetainedL1 B admDom admSh ⟨x⟩ W v) (salt : ℕ → Dig),
        wholeJointSecond B admDom admSh ⟨x⟩ W v (ZkSDXLC1.lcJointShift2 B admDom admSh ⟨x⟩ W v x1) salt ≠
          wholeJointSecond B admDom admSh ⟨x⟩ W v x1 salt

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨admX,rfl,?_⟩
  intro dBase rJ tJ rB tB B W
  obtain ⟨v,ha,_⟩ := ZkSNVGood.exists_goodBranches_adm dBase rJ tJ rB tB B ⟨admX⟩ W
  exact ⟨v,ha,fun vd y cs => whole_ready B admDom admSh ⟨admX⟩ CompleteSVJ.jConfigPinsS_adm W v vd ha y cs,
    whole_joint_failure2 B admDom admSh ⟨admX⟩ W v⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DWholeTower
